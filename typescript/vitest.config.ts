import { defineConfig } from 'vitest/config';

export default defineConfig({
  test: {
    include: ['tests/**/*.test.ts'],
    globals: true,
    // [VER-003]: every verify() of the suite checks the attempt rules.
    setupFiles: ['tests/setup/attempt-rules.ts'],
  },
  bench: {
    include: ['tests/**/*.bench.ts'],
    globals: true,
  },
});
