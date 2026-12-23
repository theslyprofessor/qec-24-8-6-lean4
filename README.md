# qec-24-8-6-lean4: Machine-Checked Pure-Kernel Lean 4 Proof of the `[[24, 8, 6]]_2` Quantum Stabilizer Code

Self-contained Lean `4.36.0` + Mathlib pure-kernel formalization (zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) certifying an explicit pure `GF(4)`-linear Hermitian self-orthogonal **`[[24, 8, 6]]_2`** quantum stabilizer code.

The compared headline theorem `QEC24_8_6.quantum_code_24_8_6_parameters` mechanically verifies Hermitian self-orthogonality, full `GF(4)`-rank `8` (`k = 8` logical qubits), purity and dual/logical minimum distance `d >= 6`, and an explicit weight-`6` logical operator establishing exact minimum distance `d = 6`.

## Code Construction

Under the Calderbank-Rains-Shor-Sloane (1998) `GF(4)` Hermitian stabilizer construction, a `GF(4)`-linear `[n, s]` code `C` with `C <= C^perp_H` and dual minimum distance `d = wt_min(C^perp_H)` yields a pure `[[n, n - 2s, d]]_2` binary quantum stabilizer code.

Here `n = 24`, `s = 8`, `k = n - 2s = 8`, and the `8 x 24` generator matrix `H` over `GF(4)` (`omega^2 + omega + 1 = 0`) arises from a repeated-root even-`m` (`m = 6`, `ell = 4`, height 2) 4-quasi-cyclic construction invariant under simultaneous cyclic shifts within each of the four length-6 blocks (`Z_6` automorphism). Its reduced row echelon form has pivot columns `{0, 1, 2, 3, 4, 5, 6, 12}`.

## Proof Architecture (Pure Kernel, Zero `native_decide`)

All theorems are verified purely inside the Lean 4 kernel without `native_decide` or external oracles:

1. **Hermitian self-orthogonality (`QEC24_8_6.hermitian_self_orthogonal`)**:
   Proves `H * H^dagger = 0` over `GF(4)` for all `i, j : Fin 8`.
2. **Exact rank (`QEC24_8_6.stabilizer_full_rank`)**:
   Proves `GF(4)`-linear independence of all `s = 8` rows of `H` via the systematic pivot columns `{0, 1, 2, 3, 4, 5, 6, 12}`, certifying `k = 24 - 2 * 8 = 8` logical qubits.
3. **Purity and lower bound `d >= 6` (`QEC24_8_6.dual_min_distance_ge_six`)**:
   Uses the `Z_6` block-cyclic shift automorphism and `GF(4)^*` scalar invariance of `C^perp_H`. Any nonzero dual vector `v in C^perp_H` of Hamming weight `<= 5` is shifted and scaled to a canonical dual vector `v''` whose minimum nonzero block `b in {0, 1, 2, 3}` satisfies `v''(6b) = 1` and `v''(j) = 0` for all `j < 6b`. Splitting `supp(v'') \ {6b}` (cardinality `<= 4`) into two disjoint sets of size `<= 2` writes `v'' = a + b_vec` with `syn(a) = syn(b_vec)`, where `b_vec` has weight `<= 2` (2,557 vectors) and `a` is one of 4,258 canonical weight-`<= 3` prefixes starting at `6b` with entry `1`. Inside the Lean kernel, a balanced BST `wt2Tree` of all 2,557 weight-`<= 2` syndromes is verified by `rfl` to contain every weight-`<= 2` syndrome and to exclude every one of the 4,258 canonical prefix syndromes, yielding a contradiction.
4. **Logical minimum distance `>= 6` (`QEC24_8_6.logical_min_distance_ge_six`)**:
   Immediate corollary of `dual_min_distance_ge_six` for every `v in C^perp_H \ C`.
5. **Exact distance `d = 6` (`QEC24_8_6.witness_exact_distance_six`)**:
   Exhibits an explicit weight-6 vector `witness in C^perp_H \ C` supported at coordinates `{0, 1, 2, 3, 6, 11}` with entries `(1, 1, omega, 1, 1, omega^2)`, proving `InHermitianDual witness`, `not InStabilizerCode witness`, and `hammingWeight witness = 6`.
6. **Combined certification (`QEC24_8_6.quantum_code_24_8_6_parameters`)**:
   Conjunction of Theorems 1 through 5 (the single compared headline theorem in `comparator.json`).

## Formalized Theorems

Declared in `Challenge.lean` and proved in `Solution.lean` (without importing `Challenge.lean`):

- `QEC24_8_6.quantum_code_24_8_6_parameters` (compared headline theorem)
- `QEC24_8_6.hermitian_self_orthogonal`
- `QEC24_8_6.stabilizer_full_rank`
- `QEC24_8_6.dual_min_distance_ge_six`
- `QEC24_8_6.logical_min_distance_ge_six`
- `QEC24_8_6.witness_exact_distance_six`

## References

1. **A. R. Calderbank, E. M. Rains, P. W. Shor, and N. J. A. Sloane (1998)**, *Quantum Error Correction via Codes over GF(4)*, IEEE Trans. Inform. Theory 44 (1998), 1369-1387.
2. **Markus Grassl**, *Bounds on the minimum distance of linear codes and quantum codes*, [`https://codetables.de`](https://codetables.de) (background reference table compiling known parameter bounds for binary quantum stabilizer codes).

## Verification

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- Build: `lake build Challenge Solution` completes with 0 errors and 0 warnings in `Solution.lean`.
- Audit: `Solution.lean` does not import `Challenge.lean`, and contains 0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 custom axioms.
- `#print axioms QEC24_8_6.quantum_code_24_8_6_parameters` returns exclusively `[propext, Classical.choice, Quot.sound]`.
