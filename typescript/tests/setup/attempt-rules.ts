import { beforeAll } from 'vitest';
import type { SmtVerificationResult } from '../../src/verification/smt-verification-result.js';
import type { SmtVerifier as SmtVerifierInstance } from '../../src/verification/smt-verifier.js';

/**
 * [VER-003] s12-s16 on every `verify()` the suite runs, the TypeScript mirror of the Rust debug
 * assertion in `finish`: at least one attempt, none with an empty reason, exactly one `decided`
 * exactly when the verdict is `proven` or `violated`, on the result's route, and no attempt after a
 * `stopped` one.
 */
export function attemptsViolation(result: SmtVerificationResult): string | null {
  const attempts = result.attempts ?? [];
  if (attempts.length === 0) return 'no attempt';
  if (attempts.some(a => a.reason === '')) return 'an attempt with an empty reason';
  const decided = attempts.filter(a => a.outcome === 'decided');
  const expected = result.verdict.type === 'unknown' ? 0 : 1;
  if (decided.length !== expected) return `${decided.length} decided attempt(s) for ${result.verdict.type}`;
  if (decided.length > 0 && decided[0]!.route !== result.route) {
    return `decided on ${decided[0]!.route}, result on ${result.route}`;
  }
  const stopped = attempts.findIndex(a => a.outcome === 'stopped');
  if (stopped >= 0 && stopped !== attempts.length - 1) return 'an attempt after a stopped one';
  return null;
}

// Imported once the test file is collected, so the verifier is the one its `vi.mock` seams
// rewired: a static import here would load the module graph before the mocks apply.
beforeAll(async () => {
  const { SmtVerifier } = await import('../../src/verification/smt-verifier.js');
  const verify = SmtVerifier.prototype.verify;
  if ((verify as { checked?: true }).checked) return;
  const checked = async function (this: SmtVerifierInstance): Promise<SmtVerificationResult> {
    const result = await verify.call(this);
    const violation = attemptsViolation(result);
    if (violation !== null) {
      throw new Error(
        `VER-003 attempts rule broken: ${violation}\n${JSON.stringify(result.attempts, null, 2)}\n${result.report}`,
      );
    }
    return result;
  };
  SmtVerifier.prototype.verify = Object.assign(checked, { checked: true as const });
});
