module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Max

/-!
# Exact Machine-Checked Quantum Stabilizer Code Parameters for a Pure `[[24, 8, 6]]_2` Code

Self-contained Lean 4.36.0 + Mathlib proof (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
- `QEC24_8_6.hermitian_self_orthogonal`
- `QEC24_8_6.stabilizer_full_rank`
- `QEC24_8_6.dual_min_distance_ge_six`
- `QEC24_8_6.logical_min_distance_ge_six`
- `QEC24_8_6.witness_exact_distance_six`
- `QEC24_8_6.quantum_code_24_8_6_parameters`

Does not import `Challenge.lean`.
-/

open scoped BigOperators
open Finset

namespace QEC24_8_6

/-- The finite field `GF(4) = {0, 1, ω, ω^2}` with `ω^2 + ω + 1 = 0`. -/
public inductive GF4 where
  | zero : GF4
  | one : GF4
  | w : GF4
  | w2 : GF4
  deriving DecidableEq, Repr

namespace GF4

@[expose] public def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, w => w2
  | one, w2 => w
  | w, one => w2
  | w, w => zero
  | w, w2 => one
  | w2, one => w
  | w2, w => one
  | w2, w2 => zero

@[expose] public def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | w, w => w2
  | w, w2 => one
  | w2, w => one
  | w2, w2 => w

/-- Frobenius conjugation `x ↦ x^2` on `GF(4)`. -/
@[expose] public def conj : GF4 → GF4
  | zero => zero
  | one => one
  | w => w2
  | w2 => w

public instance : Zero GF4 := ⟨zero⟩
public instance : One GF4 := ⟨one⟩
public instance : Add GF4 := ⟨add⟩
public instance : Neg GF4 := ⟨id⟩
public instance : Mul GF4 := ⟨mul⟩

public instance : AddCommMonoid GF4 where
  add := add
  zero := zero
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  nsmul := nsmulRec

private def inv : GF4 → GF4
  | zero => zero
  | one => one
  | w => w2
  | w2 => w

private def beq : GF4 → GF4 → Bool
  | zero, zero => true
  | one, one => true
  | w, w => true
  | w2, w2 => true
  | _, _ => false

private def lt : GF4 → GF4 → Bool
  | zero, zero => false | zero, _ => true
  | one, zero => false | one, one => false | one, _ => true
  | w, w2 => true | w, _ => false
  | w2, _ => false

private lemma add_eq_zero_iff (a b : GF4) : a + b = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [HAdd.hAdd, Add.add, add, OfNat.ofNat, Zero.zero]
private lemma mul_zero (a : GF4) : a * 0 = 0 := by cases a <;> rfl
private lemma zero_mul (a : GF4) : 0 * a = 0 := by cases a <;> rfl
private lemma mul_one (a : GF4) : a * 1 = a := by cases a <;> rfl
private lemma mul_assoc (a b c : GF4) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma mul_comm (a b : GF4) : a * b = b * a := by
  cases a <;> cases b <;> rfl
private lemma mul_add (a b c : GF4) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma add_mul (a b c : GF4) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma conj_mul (a b : GF4) : conj (a * b) = conj a * conj b := by
  cases a <;> cases b <;> rfl
private lemma beq_iff (a b : GF4) : a.beq b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beq]
private lemma inv_mul_self {a : GF4} (h : a ≠ 0) : inv a * a = .one := by
  cases a with | zero => exact absurd rfl h | one => rfl | w => rfl | w2 => rfl
private lemma inv_ne_zero {a : GF4} (h : a ≠ 0) : inv a ≠ 0 := by
  cases a with
  | zero => exact absurd rfl h
  | one => decide
  | w => decide
  | w2 => decide
private lemma mul_ne_zero {a b : GF4} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a <;> cases b <;> simp [HMul.hMul, Mul.mul, mul, OfNat.ofNat, Zero.zero] at ha hb ⊢

end GF4

/-- Row 0 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row0 : Fin 24 → GF4
  | ⟨0, _⟩ => .one | ⟨9, _⟩ => .one | ⟨10, _⟩ => .one | ⟨11, _⟩ => .w2
  | ⟨13, _⟩ => .w | ⟨14, _⟩ => .one | ⟨15, _⟩ => .w2 | ⟨16, _⟩ => .w2
  | ⟨17, _⟩ => .w | ⟨18, _⟩ => .w2 | ⟨19, _⟩ => .w2 | ⟨21, _⟩ => .one
  | ⟨22, _⟩ => .w | ⟨23, _⟩ => .w
  | _ => .zero

/-- Row 1 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row1 : Fin 24 → GF4
  | ⟨1, _⟩ => .one | ⟨7, _⟩ => .one | ⟨8, _⟩ => .w | ⟨9, _⟩ => .w2
  | ⟨11, _⟩ => .w2 | ⟨13, _⟩ => .one | ⟨14, _⟩ => .w2 | ⟨15, _⟩ => .w
  | ⟨17, _⟩ => .one | ⟨18, _⟩ => .one | ⟨19, _⟩ => .one | ⟨20, _⟩ => .one
  | ⟨21, _⟩ => .one | ⟨23, _⟩ => .one
  | _ => .zero

/-- Row 2 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row2 : Fin 24 → GF4
  | ⟨2, _⟩ => .one | ⟨7, _⟩ => .one | ⟨8, _⟩ => .w2 | ⟨9, _⟩ => .one
  | ⟨10, _⟩ => .w | ⟨11, _⟩ => .w | ⟨14, _⟩ => .w | ⟨15, _⟩ => .w2
  | ⟨18, _⟩ => .w2 | ⟨19, _⟩ => .one | ⟨21, _⟩ => .one | ⟨22, _⟩ => .w
  | _ => .zero

/-- Row 3 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row3 : Fin 24 → GF4
  | ⟨3, _⟩ => .one | ⟨7, _⟩ => .w2 | ⟨9, _⟩ => .one | ⟨10, _⟩ => .w
  | ⟨11, _⟩ => .w2 | ⟨13, _⟩ => .one | ⟨15, _⟩ => .one | ⟨16, _⟩ => .w2
  | ⟨17, _⟩ => .w | ⟨19, _⟩ => .one | ⟨20, _⟩ => .one | ⟨21, _⟩ => .one
  | ⟨22, _⟩ => .one | ⟨23, _⟩ => .one
  | _ => .zero

/-- Row 4 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row4 : Fin 24 → GF4
  | ⟨4, _⟩ => .one | ⟨7, _⟩ => .one | ⟨8, _⟩ => .one | ⟨9, _⟩ => .w2
  | ⟨13, _⟩ => .one | ⟨15, _⟩ => .w2 | ⟨16, _⟩ => .w | ⟨17, _⟩ => .one
  | ⟨18, _⟩ => .w | ⟨19, _⟩ => .w | ⟨20, _⟩ => .w2 | ⟨23, _⟩ => .w
  | _ => .zero

/-- Row 5 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row5 : Fin 24 → GF4
  | ⟨5, _⟩ => .one | ⟨8, _⟩ => .one | ⟨9, _⟩ => .one | ⟨10, _⟩ => .w2
  | ⟨13, _⟩ => .w | ⟨14, _⟩ => .w | ⟨15, _⟩ => .one | ⟨16, _⟩ => .one
  | ⟨17, _⟩ => .one | ⟨19, _⟩ => .one | ⟨20, _⟩ => .w2 | ⟨21, _⟩ => .one
  | ⟨22, _⟩ => .w2 | ⟨23, _⟩ => .one
  | _ => .zero

/-- Row 6 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row6 : Fin 24 → GF4
  | ⟨6, _⟩ => .one | ⟨7, _⟩ => .w | ⟨8, _⟩ => .w2 | ⟨9, _⟩ => .one
  | ⟨10, _⟩ => .w | ⟨11, _⟩ => .w2 | ⟨13, _⟩ => .w2 | ⟨15, _⟩ => .w
  | ⟨17, _⟩ => .one | ⟨19, _⟩ => .one | ⟨21, _⟩ => .w2 | ⟨23, _⟩ => .w
  | _ => .zero

/-- Row 7 of the `8 × 24` `GF(4)` stabilizer generator matrix `H`. -/
@[expose] public def row7 : Fin 24 → GF4
  | ⟨12, _⟩ => .one | ⟨13, _⟩ => .w | ⟨14, _⟩ => .w2 | ⟨15, _⟩ => .one
  | ⟨16, _⟩ => .w | ⟨17, _⟩ => .w2 | ⟨18, _⟩ => .w | ⟨19, _⟩ => .w2
  | ⟨20, _⟩ => .one | ⟨21, _⟩ => .w | ⟨22, _⟩ => .w2 | ⟨23, _⟩ => .one
  | _ => .zero

/-- The `8 × 24` `GF(4)` stabilizer generator matrix `H` of the pure `[[24, 8, 6]]_2`
quantum stabilizer code. -/
@[expose] public def H (i : Fin 8) (c : Fin 24) : GF4 :=
  match i with
  | ⟨0, _⟩ => row0 c
  | ⟨1, _⟩ => row1 c
  | ⟨2, _⟩ => row2 c
  | ⟨3, _⟩ => row3 c
  | ⟨4, _⟩ => row4 c
  | ⟨5, _⟩ => row5 c
  | ⟨6, _⟩ => row6 c
  | ⟨7, _⟩ => row7 c

/-- Hamming weight of a `GF(4)^24` vector. -/
@[expose] public def hammingWeight (v : Fin 24 → GF4) : ℕ :=
  (Finset.univ.filter fun j : Fin 24 => v j ≠ 0).card

/-- Hermitian inner product `⟨u, v⟩_H = ∑_j u_j · v_j^2` on `GF(4)^24`. -/
@[expose] public def hermitianInner (u v : Fin 24 → GF4) : GF4 :=
  ∑ j : Fin 24, u j * GF4.conj (v j)

/-- Membership in the `GF(4)`-linear stabilizer code `C = rowspace(H)`. -/
@[expose] public def InStabilizerCode (v : Fin 24 → GF4) : Prop :=
  ∃ c : Fin 8 → GF4, ∀ j : Fin 24, v j = ∑ i : Fin 8, c i * H i j

/-- Membership in the Hermitian dual `C^⊥_H = { v ∈ GF(4)^24 | H · v† = 0 }`. -/
@[expose] public def InHermitianDual (v : Fin 24 → GF4) : Prop :=
  ∀ i : Fin 8, hermitianInner (H i) v = 0

/-- Explicit weight-6 logical operator in `C^⊥_H \ C`. -/
@[expose] public def witness : Fin 24 → GF4
  | ⟨0, _⟩ => .one
  | ⟨1, _⟩ => .one
  | ⟨2, _⟩ => .w
  | ⟨3, _⟩ => .one
  | ⟨6, _⟩ => .one
  | ⟨11, _⟩ => .w2
  | _ => .zero

/-! ### Part 1: Hermitian Self-Orthogonality, Full Rank, and Weight-6 Witness -/

/-- Theorem 1: Exact `GF(4)` Hermitian self-orthogonality `H · H† = 0`. -/
public theorem hermitian_self_orthogonal :
    ∀ i j : Fin 8, hermitianInner (H i) (H j) = 0 := by
  decide

private def pivotCol : Fin 8 → Fin 24
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨2, by omega⟩
  | ⟨3, _⟩ => ⟨3, by omega⟩
  | ⟨4, _⟩ => ⟨4, by omega⟩
  | ⟨5, _⟩ => ⟨5, by omega⟩
  | ⟨6, _⟩ => ⟨6, by omega⟩
  | ⟨7, _⟩ => ⟨12, by omega⟩

private lemma H_pivot (i k : Fin 8) :
    H i (pivotCol k) = if i = k then GF4.one else GF4.zero := by
  revert i k; decide

private lemma sum_pivot_eq (c : Fin 8 → GF4) (i : Fin 8) :
    ∑ k : Fin 8, c k * H k (pivotCol i) = c i := by
  calc
    ∑ k : Fin 8, c k * H k (pivotCol i)
        = ∑ k : Fin 8, if k = i then c i else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [H_pivot]
          split_ifs with hki
          · subst hki; exact GF4.mul_one _
          · exact GF4.mul_zero _
    _ = c i := by simp

/-- Theorem 2: Exact `GF(4)`-rank `s = 8 = (24 - 8) / 2` (linear independence of rows of `H`). -/
public theorem stabilizer_full_rank :
    ∀ c : Fin 8 → GF4, (∀ j : Fin 24, ∑ i : Fin 8, c i * H i j = 0) → ∀ i : Fin 8, c i = 0 := by
  intro c hc i
  have h := hc (pivotCol i)
  rw [sum_pivot_eq] at h
  exact h

/-- Theorem 5: Explicit weight-6 logical operator in `C^⊥_H \ C`, establishing exact `d = 6`. -/
public theorem witness_exact_distance_six :
    InHermitianDual witness ∧ ¬ InStabilizerCode witness ∧ hammingWeight witness = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    revert i
    decide
  · rintro ⟨c, hc⟩
    have hc_eq : ∀ i : Fin 8, c i = witness (pivotCol i) := by
      intro i
      have h := hc (pivotCol i)
      rw [sum_pivot_eq] at h
      exact h.symm
    have h7 := hc ⟨7, by omega⟩
    have hsum7 : ∑ i : Fin 8, c i * H i ⟨7, by omega⟩ =
        ∑ i : Fin 8, witness (pivotCol i) * H i ⟨7, by omega⟩ :=
      Finset.sum_congr rfl fun i _ => by rw [hc_eq i]
    rw [hsum7] at h7
    have hne : witness ⟨7, by omega⟩ ≠
        ∑ i : Fin 8, witness (pivotCol i) * H i ⟨7, by omega⟩ := by
      decide
    exact hne h7
  · decide

/-! ### Part 2: `Z_6` Block-Cyclic Shift and `GF(4)^*` Scaling Invariance -/

private def shiftIdx (j : Fin 24) : Fin 24 :=
  ⟨(j.val / 6) * 6 + (j.val % 6 + 1) % 6, by omega⟩

private def shiftIdxInv (j : Fin 24) : Fin 24 :=
  ⟨(j.val / 6) * 6 + (j.val % 6 + 5) % 6, by omega⟩

private lemma shiftIdx_left_inv (j : Fin 24) : shiftIdxInv (shiftIdx j) = j := by
  revert j; decide

private lemma shiftIdx_right_inv (j : Fin 24) : shiftIdx (shiftIdxInv j) = j := by
  revert j; decide

private def shiftEquiv : Fin 24 ≃ Fin 24 where
  toFun := shiftIdx
  invFun := shiftIdxInv
  left_inv := shiftIdx_left_inv
  right_inv := shiftIdx_right_inv

private def shiftVec (v : Fin 24 → GF4) : Fin 24 → GF4 :=
  fun j => v (shiftIdxInv j)

private def shiftMat (i k : Fin 8) : GF4 :=
  H i (shiftIdx (pivotCol k))

private lemma H_shift_eq (i : Fin 8) (j : Fin 24) :
    H i (shiftIdx j) = ∑ k : Fin 8, shiftMat i k * H k j := by
  revert i j; decide

private lemma sum_mul_right {α : Type*} (s : Finset α) (f : α → GF4) (c : GF4) :
    (∑ x ∈ s, f x) * c = ∑ x ∈ s, f x * c := by
  induction s using Finset.cons_induction with
  | empty => simp [GF4.zero_mul]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, GF4.add_mul, ih]

private lemma mul_sum_left {α : Type*} (s : Finset α) (c : GF4) (f : α → GF4) :
    c * (∑ x ∈ s, f x) = ∑ x ∈ s, c * f x := by
  induction s using Finset.cons_induction with
  | empty => simp [GF4.mul_zero]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, GF4.mul_add, ih]

private lemma inHermitianDual_shiftVec {v : Fin 24 → GF4} (hv : InHermitianDual v) :
    InHermitianDual (shiftVec v) := by
  intro i
  unfold hermitianInner shiftVec
  rw [← Equiv.sum_comp shiftEquiv (fun j => H i j * GF4.conj (v (shiftIdxInv j)))]
  simp only [shiftEquiv, Equiv.coe_fn_mk, shiftIdx_left_inv]
  have h1 : (∑ j : Fin 24, H i (shiftIdx j) * GF4.conj (v j)) =
      ∑ j : Fin 24, ∑ k : Fin 8, shiftMat i k * (H k j * GF4.conj (v j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [H_shift_eq, sum_mul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact GF4.mul_assoc _ _ _
  rw [h1, Finset.sum_comm]
  have h2 : ∀ k : Fin 8, (∑ j : Fin 24, shiftMat i k * (H k j * GF4.conj (v j))) = 0 := by
    intro k
    rw [← mul_sum_left]
    have hk : (∑ j : Fin 24, H k j * GF4.conj (v j)) = 0 := hv k
    rw [hk, GF4.mul_zero]
  simp [h2]

private lemma inHermitianDual_shiftVec_iter (r : ℕ) {v : Fin 24 → GF4} (hv : InHermitianDual v) :
    InHermitianDual (shiftVec^[r] v) := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact inHermitianDual_shiftVec ih

private lemma hammingWeight_shiftVec (v : Fin 24 → GF4) :
    hammingWeight (shiftVec v) = hammingWeight v := by
  unfold hammingWeight shiftVec
  refine Finset.card_bij (fun j _ => shiftIdxInv j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro a _ b _ hab
    have := congrArg shiftIdx hab
    simpa [shiftIdx_right_inv] using this
  · intro j hj
    refine ⟨shiftIdx j, ?_, shiftIdx_left_inv j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rwa [shiftIdx_left_inv]

private lemma hammingWeight_shiftVec_iter (r : ℕ) (v : Fin 24 → GF4) :
    hammingWeight (shiftVec^[r] v) = hammingWeight v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', hammingWeight_shiftVec, ih]

private lemma shiftVec_iter_eval (r : ℕ) (v : Fin 24 → GF4) (j : Fin 24) :
    (shiftVec^[r] v) j = v (shiftIdxInv^[r] j) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact ih (shiftIdxInv j)

private lemma shiftIdxInv_block (j : Fin 24) : (shiftIdxInv j).val / 6 = j.val / 6 := by
  unfold shiftIdxInv
  dsimp only
  omega

private lemma shiftIdxInv_iter_block (r : ℕ) (j : Fin 24) :
    (shiftIdxInv^[r] j).val / 6 = j.val / 6 := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    rw [ih (shiftIdxInv j), shiftIdxInv_block]

private lemma shiftIdxInv_iter_at_zero (b : Fin 4) (r : Fin 6) :
    shiftIdxInv^[r.val] ⟨b.val * 6, by omega⟩ =
      ⟨b.val * 6 + (6 - r.val) % 6, by omega⟩ := by
  revert b r; decide

private def scaleVec (α : GF4) (v : Fin 24 → GF4) : Fin 24 → GF4 :=
  fun j => α * v j

private lemma inHermitianDual_scaleVec (α : GF4) {v : Fin 24 → GF4} (hv : InHermitianDual v) :
    InHermitianDual (scaleVec α v) := by
  intro i
  unfold hermitianInner scaleVec
  have h1 : (∑ j : Fin 24, H i j * GF4.conj (α * v j)) =
      GF4.conj α * ∑ j : Fin 24, H i j * GF4.conj (v j) := by
    rw [mul_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [GF4.conj_mul, ← GF4.mul_assoc, GF4.mul_comm (H i j) (GF4.conj α), GF4.mul_assoc]
  have hi : (∑ j : Fin 24, H i j * GF4.conj (v j)) = 0 := hv i
  rw [h1, hi, GF4.mul_zero]

private lemma hammingWeight_scaleVec {α : GF4} (hα : α ≠ 0) (v : Fin 24 → GF4) :
    hammingWeight (scaleVec α v) = hammingWeight v := by
  unfold hammingWeight scaleVec
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h hv
    rw [hv, GF4.mul_zero] at h
    exact h rfl
  · intro hv
    exact GF4.mul_ne_zero hα hv

/-! ### Part 3: 8-Coordinate Syndrome Structure and Balanced BST Certificate -/

private structure Syn where
  s0 : GF4
  s1 : GF4
  s2 : GF4
  s3 : GF4
  s4 : GF4
  s5 : GF4
  s6 : GF4
  s7 : GF4
  deriving DecidableEq

private def Syn.zero : Syn :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

private def Syn.add (a b : Syn) : Syn :=
  ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3,
   a.s4 + b.s4, a.s5 + b.s5, a.s6 + b.s6, a.s7 + b.s7⟩

private def Syn.beq (a b : Syn) : Bool :=
  a.s0.beq b.s0 && a.s1.beq b.s1 && a.s2.beq b.s2 && a.s3.beq b.s3 &&
  a.s4.beq b.s4 && a.s5.beq b.s5 && a.s6.beq b.s6 && a.s7.beq b.s7

private def Syn.isZero (a : Syn) : Bool :=
  a.beq Syn.zero

private def Syn.lt (a b : Syn) : Bool :=
  if a.s0.beq b.s0 then
  if a.s1.beq b.s1 then
  if a.s2.beq b.s2 then
  if a.s3.beq b.s3 then
  if a.s4.beq b.s4 then
  if a.s5.beq b.s5 then
  if a.s6.beq b.s6 then a.s7.lt b.s7
  else a.s6.lt b.s6 else a.s5.lt b.s5 else a.s4.lt b.s4
  else a.s3.lt b.s3 else a.s2.lt b.s2 else a.s1.lt b.s1 else a.s0.lt b.s0

private instance : Zero Syn := ⟨Syn.zero⟩
private instance : Add Syn := ⟨Syn.add⟩

private instance : AddCommMonoid Syn where
  add := Syn.add
  zero := Syn.zero
  add_assoc := by
    rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ ⟨c0,c1,c2,c3,c4,c5,c6,c7⟩
    change Syn.mk ((a0 + b0) + c0) ((a1 + b1) + c1) ((a2 + b2) + c2) ((a3 + b3) + c3)
      ((a4 + b4) + c4) ((a5 + b5) + c5) ((a6 + b6) + c6) ((a7 + b7) + c7) =
      Syn.mk (a0 + (b0 + c0)) (a1 + (b1 + c1)) (a2 + (b2 + c2)) (a3 + (b3 + c3))
      (a4 + (b4 + c4)) (a5 + (b5 + c5)) (a6 + (b6 + c6)) (a7 + (b7 + c7))
    simp [add_assoc]
  zero_add := by
    rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
    change Syn.mk (0 + a0) (0 + a1) (0 + a2) (0 + a3) (0 + a4) (0 + a5) (0 + a6) (0 + a7) = _
    simp
  add_zero := by
    rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
    change Syn.mk (a0 + 0) (a1 + 0) (a2 + 0) (a3 + 0) (a4 + 0) (a5 + 0) (a6 + 0) (a7 + 0) = _
    simp
  add_comm := by
    rintro ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
    change Syn.mk (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) =
      Syn.mk (b0 + a0) (b1 + a1) (b2 + a2) (b3 + a3) (b4 + a4) (b5 + a5) (b6 + a6) (b7 + a7)
    simp [add_comm]
  nsmul := nsmulRec

private lemma Syn.isZero_iff (a : Syn) : a.isZero = true ↔ a = 0 := by
  rcases a with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  change (a0.beq .zero && a1.beq .zero && a2.beq .zero && a3.beq .zero &&
    a4.beq .zero && a5.beq .zero && a6.beq .zero && a7.beq .zero) = true ↔
    Syn.mk a0 a1 a2 a3 a4 a5 a6 a7 = Syn.mk .zero .zero .zero .zero .zero .zero .zero .zero
  simp [GF4.beq_iff, Bool.and_eq_true, and_assoc]

private lemma Syn.add_eq_zero_iff (a b : Syn) : a + b = 0 ↔ a = b := by
  rcases a with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  rcases b with ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩
  change Syn.mk (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) =
    Syn.mk 0 0 0 0 0 0 0 0 ↔ _
  simp [GF4.add_eq_zero_iff]

private def colSyn (c : Fin 24) (x : GF4) : Syn :=
  ⟨H ⟨0, by omega⟩ c * x.conj, H ⟨1, by omega⟩ c * x.conj,
   H ⟨2, by omega⟩ c * x.conj, H ⟨3, by omega⟩ c * x.conj,
   H ⟨4, by omega⟩ c * x.conj, H ⟨5, by omega⟩ c * x.conj,
   H ⟨6, by omega⟩ c * x.conj, H ⟨7, by omega⟩ c * x.conj⟩

private def colSynFast : ℕ → GF4 → Syn
  | 0, .one => ⟨.one,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 0, .w => ⟨.w2,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 0, .w2 => ⟨.w,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 1, .one => ⟨.zero,.one,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 1, .w => ⟨.zero,.w2,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 1, .w2 => ⟨.zero,.w,.zero,.zero,.zero,.zero,.zero,.zero⟩
  | 2, .one => ⟨.zero,.zero,.one,.zero,.zero,.zero,.zero,.zero⟩
  | 2, .w => ⟨.zero,.zero,.w2,.zero,.zero,.zero,.zero,.zero⟩
  | 2, .w2 => ⟨.zero,.zero,.w,.zero,.zero,.zero,.zero,.zero⟩
  | 3, .one => ⟨.zero,.zero,.zero,.one,.zero,.zero,.zero,.zero⟩
  | 3, .w => ⟨.zero,.zero,.zero,.w2,.zero,.zero,.zero,.zero⟩
  | 3, .w2 => ⟨.zero,.zero,.zero,.w,.zero,.zero,.zero,.zero⟩
  | 4, .one => ⟨.zero,.zero,.zero,.zero,.one,.zero,.zero,.zero⟩
  | 4, .w => ⟨.zero,.zero,.zero,.zero,.w2,.zero,.zero,.zero⟩
  | 4, .w2 => ⟨.zero,.zero,.zero,.zero,.w,.zero,.zero,.zero⟩
  | 5, .one => ⟨.zero,.zero,.zero,.zero,.zero,.one,.zero,.zero⟩
  | 5, .w => ⟨.zero,.zero,.zero,.zero,.zero,.w2,.zero,.zero⟩
  | 5, .w2 => ⟨.zero,.zero,.zero,.zero,.zero,.w,.zero,.zero⟩
  | 6, .one => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.one,.zero⟩
  | 6, .w => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w2,.zero⟩
  | 6, .w2 => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w,.zero⟩
  | 7, .one => ⟨.zero,.one,.one,.w2,.one,.zero,.w,.zero⟩
  | 7, .w => ⟨.zero,.w2,.w2,.w,.w2,.zero,.one,.zero⟩
  | 7, .w2 => ⟨.zero,.w,.w,.one,.w,.zero,.w2,.zero⟩
  | 8, .one => ⟨.zero,.w,.w2,.zero,.one,.one,.w2,.zero⟩
  | 8, .w => ⟨.zero,.one,.w,.zero,.w2,.w2,.w,.zero⟩
  | 8, .w2 => ⟨.zero,.w2,.one,.zero,.w,.w,.one,.zero⟩
  | 9, .one => ⟨.one,.w2,.one,.one,.w2,.one,.one,.zero⟩
  | 9, .w => ⟨.w2,.w,.w2,.w2,.w,.w2,.w2,.zero⟩
  | 9, .w2 => ⟨.w,.one,.w,.w,.one,.w,.w,.zero⟩
  | 10, .one => ⟨.one,.zero,.w,.w,.zero,.w2,.w,.zero⟩
  | 10, .w => ⟨.w2,.zero,.one,.one,.zero,.w,.one,.zero⟩
  | 10, .w2 => ⟨.w,.zero,.w2,.w2,.zero,.one,.w2,.zero⟩
  | 11, .one => ⟨.w2,.w2,.w,.w2,.zero,.zero,.w2,.zero⟩
  | 11, .w => ⟨.w,.w,.one,.w,.zero,.zero,.w,.zero⟩
  | 11, .w2 => ⟨.one,.one,.w2,.one,.zero,.zero,.one,.zero⟩
  | 12, .one => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.one⟩
  | 12, .w => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.w2⟩
  | 12, .w2 => ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.w⟩
  | 13, .one => ⟨.w,.one,.zero,.one,.one,.w,.w2,.w⟩
  | 13, .w => ⟨.one,.w2,.zero,.w2,.w2,.one,.w,.one⟩
  | 13, .w2 => ⟨.w2,.w,.zero,.w,.w,.w2,.one,.w2⟩
  | 14, .one => ⟨.one,.w2,.w,.zero,.zero,.w,.zero,.w2⟩
  | 14, .w => ⟨.w2,.w,.one,.zero,.zero,.one,.zero,.w⟩
  | 14, .w2 => ⟨.w,.one,.w2,.zero,.zero,.w2,.zero,.one⟩
  | 15, .one => ⟨.w2,.w,.w2,.one,.w2,.one,.w,.one⟩
  | 15, .w => ⟨.w,.one,.w,.w2,.w,.w2,.one,.w2⟩
  | 15, .w2 => ⟨.one,.w2,.one,.w,.one,.w,.w2,.w⟩
  | 16, .one => ⟨.w2,.zero,.zero,.w2,.w,.one,.zero,.w⟩
  | 16, .w => ⟨.w,.zero,.zero,.w,.one,.w2,.zero,.one⟩
  | 16, .w2 => ⟨.one,.zero,.zero,.one,.w2,.w,.zero,.w2⟩
  | 17, .one => ⟨.w,.one,.zero,.w,.one,.one,.one,.w2⟩
  | 17, .w => ⟨.one,.w2,.zero,.one,.w2,.w2,.w2,.w⟩
  | 17, .w2 => ⟨.w2,.w,.zero,.w2,.w,.w,.w,.one⟩
  | 18, .one => ⟨.w2,.one,.w2,.zero,.w,.zero,.zero,.w⟩
  | 18, .w => ⟨.w,.w2,.w,.zero,.one,.zero,.zero,.one⟩
  | 18, .w2 => ⟨.one,.w,.one,.zero,.w2,.zero,.zero,.w2⟩
  | 19, .one => ⟨.w2,.one,.one,.one,.w,.one,.one,.w2⟩
  | 19, .w => ⟨.w,.w2,.w2,.w2,.one,.w2,.w2,.w⟩
  | 19, .w2 => ⟨.one,.w,.w,.w,.w2,.w,.w,.one⟩
  | 20, .one => ⟨.zero,.one,.zero,.one,.w2,.w2,.zero,.one⟩
  | 20, .w => ⟨.zero,.w2,.zero,.w2,.w,.w,.zero,.w2⟩
  | 20, .w2 => ⟨.zero,.w,.zero,.w,.one,.one,.zero,.w⟩
  | 21, .one => ⟨.one,.one,.one,.one,.zero,.one,.w2,.w⟩
  | 21, .w => ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w,.one⟩
  | 21, .w2 => ⟨.w,.w,.w,.w,.zero,.w,.one,.w2⟩
  | 22, .one => ⟨.w,.zero,.w,.one,.zero,.w2,.zero,.w2⟩
  | 22, .w => ⟨.one,.zero,.one,.w2,.zero,.w,.zero,.w⟩
  | 22, .w2 => ⟨.w2,.zero,.w2,.w,.zero,.one,.zero,.one⟩
  | 23, .one => ⟨.w,.one,.zero,.one,.w,.one,.w,.one⟩
  | 23, .w => ⟨.one,.w2,.zero,.w2,.one,.w2,.one,.w2⟩
  | 23, .w2 => ⟨.w2,.w,.zero,.w,.w2,.w,.w2,.w⟩
  | _, _ => Syn.zero

private lemma colSynFast_eq (c : Fin 24) (x : GF4) : colSynFast c.val x = colSyn c x := by
  cases x <;> revert c <;> decide

private lemma colSyn_zero (c : Fin 24) : colSyn c 0 = 0 := by
  revert c; decide

private def synOn (S : Finset (Fin 24)) (v : Fin 24 → GF4) : Syn :=
  ∑ j ∈ S, colSyn j (v j)

private lemma synOn_univ_eq_zero_of_dual {v : Fin 24 → GF4} (hv : InHermitianDual v) :
    synOn Finset.univ v = 0 := by
  have hcoord : ∀ (S : Finset (Fin 24)),
      synOn S v =
        ⟨∑ j ∈ S, H ⟨0, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨1, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨2, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨3, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨4, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨5, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨6, by omega⟩ j * GF4.conj (v j),
         ∑ j ∈ S, H ⟨7, by omega⟩ j * GF4.conj (v j)⟩ := by
    intro S
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      unfold synOn at ih ⊢
      rw [Finset.sum_cons, ih]
      simp only [Finset.sum_cons, colSyn]
      rfl
  rw [hcoord Finset.univ]
  change Syn.mk (hermitianInner (H ⟨0, by omega⟩) v) (hermitianInner (H ⟨1, by omega⟩) v)
    (hermitianInner (H ⟨2, by omega⟩) v) (hermitianInner (H ⟨3, by omega⟩) v)
    (hermitianInner (H ⟨4, by omega⟩) v) (hermitianInner (H ⟨5, by omega⟩) v)
    (hermitianInner (H ⟨6, by omega⟩) v) (hermitianInner (H ⟨7, by omega⟩) v) =
    Syn.mk 0 0 0 0 0 0 0 0
  rw [hv ⟨0, by omega⟩, hv ⟨1, by omega⟩, hv ⟨2, by omega⟩, hv ⟨3, by omega⟩,
      hv ⟨4, by omega⟩, hv ⟨5, by omega⟩, hv ⟨6, by omega⟩, hv ⟨7, by omega⟩]

private inductive Tree where
  | leaf : Tree
  | node : Syn → Tree → Tree → Tree

private def Tree.mem (t : Tree) (k : Syn) : Bool :=
  match t with
  | .leaf => false
  | .node x l r =>
    if k.beq x then true
    else if k.lt x then l.mem k
    else r.mem k

private def wt2TreeLLLL : Tree :=
  (.node ⟨.zero,.zero,.zero,.one,.zero,.w,.zero,.zero⟩
    (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.zero,.w⟩
      (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.zero,.w2⟩
        (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w,.one⟩
          (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.one,.zero⟩
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.w⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.one,.w2⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.one,.w⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w2,.w⟩
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w2,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w,.w2⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.zero,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.w2,.zero⟩
          (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.zero,.one⟩
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.w2,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.w,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.one,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.w,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.one,.zero⟩
            (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.zero,.w⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.w2,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.zero,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.zero,.one⟩ .leaf .leaf)))))
      (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.zero,.zero⟩
        (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.zero,.one⟩
          (.node ⟨.zero,.zero,.zero,.zero,.one,.one,.zero,.zero⟩
            (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.w,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.one,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.one,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.one,.w2,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.one,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.one,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.w2,.zero⟩
            (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.one,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.zero,.w2⟩ (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.w,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.w,.w,.w2,.w⟩ (.node ⟨.zero,.zero,.zero,.zero,.w,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.w,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.w,.w2,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.zero,.zero,.w2,.w2,.one,.w2⟩
          (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.w,.zero⟩
            (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.zero,.w⟩ (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.zero,.w2,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.w2,.one,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.zero,.w2,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.zero,.w2,.w2,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.one,.zero⟩
            (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.zero,.w⟩ (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.one,.zero,.one,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.w2,.zero⟩ (.node ⟨.zero,.zero,.zero,.one,.zero,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.one,.zero,.one,.w2,.w⟩ .leaf .leaf))))))
    (.node ⟨.zero,.zero,.zero,.w2,.w,.one,.zero,.w⟩
      (.node ⟨.zero,.zero,.zero,.w,.one,.zero,.zero,.zero⟩
        (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.zero,.one⟩
          (.node ⟨.zero,.zero,.zero,.one,.w2,.zero,.zero,.zero⟩
            (.node ⟨.zero,.zero,.zero,.one,.one,.zero,.one,.w2⟩ (.node ⟨.zero,.zero,.zero,.one,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.one,.zero,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.one,.w,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.one,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.one,.w2,.w,.zero,.w2⟩ (.node ⟨.zero,.zero,.zero,.one,.w2,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.w2,.zero⟩
            (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.one,.zero⟩ (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.zero,.w2⟩ (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w,.zero,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.w,.zero,.w,.one,.w2⟩ (.node ⟨.zero,.zero,.zero,.w,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.w,.zero,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w,.zero,.w2,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.zero,.w2⟩
          (.node ⟨.zero,.zero,.zero,.w,.w,.zero,.w,.one⟩
            (.node ⟨.zero,.zero,.zero,.w,.one,.w2,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.w,.one,.w,.one,.one⟩ (.node ⟨.zero,.zero,.zero,.w,.one,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w,.w,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.zero,.one⟩ (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.w,.w2,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.zero,.w2,.zero,.w,.zero,.zero⟩
            (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.w2,.zero⟩ (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.w,.zero⟩ (.node ⟨.zero,.zero,.zero,.w2,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w2,.zero,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.zero,.w2,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.w2,.zero,.w2,.w,.one⟩ (.node ⟨.zero,.zero,.zero,.w2,.zero,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w2,.w,.zero,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.zero,.zero,.one,.zero,.w2,.zero,.zero,.zero⟩
        (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.w,.zero⟩
          (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.zero,.zero⟩
            (.node ⟨.zero,.zero,.zero,.w2,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.zero,.w2,.w,.w2,.w,.w⟩ (.node ⟨.zero,.zero,.zero,.w2,.w,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.zero,.w2,.w2,.zero,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.zero,.w2⟩ (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.zero,.w⟩ (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.one,.zero,.zero,.w2,.zero,.zero⟩
            (.node ⟨.zero,.zero,.one,.zero,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.one,.zero,.zero,.one,.zero,.zero⟩ (.node ⟨.zero,.zero,.one,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.zero,.zero,.w,.w,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.one,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.one,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.one,.zero,.zero,.w2,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.zero,.w,.w,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.one,.w,.w,.w,.zero,.w2⟩
          (.node ⟨.zero,.zero,.one,.one,.w2,.one,.zero,.zero⟩
            (.node ⟨.zero,.zero,.one,.one,.zero,.w,.one,.zero⟩ (.node ⟨.zero,.zero,.one,.one,.zero,.one,.w,.one⟩ (.node ⟨.zero,.zero,.one,.one,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.one,.w,.w2,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.one,.w,.zero,.w,.w2,.w2⟩ (.node ⟨.zero,.zero,.one,.w,.zero,.zero,.w2,.one⟩ (.node ⟨.zero,.zero,.one,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.w,.one,.one,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.one,.w,.w2,.w2,.w2,.zero⟩
            (.node ⟨.zero,.zero,.one,.w,.w,.w2,.w,.one⟩ (.node ⟨.zero,.zero,.one,.w,.w,.w2,.one,.w⟩ (.node ⟨.zero,.zero,.one,.w,.w,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.w,.w2,.zero,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.one,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.zero,.zero,.one,.w2,.zero,.zero,.one,.w2⟩ (.node ⟨.zero,.zero,.one,.w2,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.one,.w2,.zero,.w2,.w2,.w2⟩ .leaf .leaf)))))))

private def wt2TreeLLLR : Tree :=
  (.node ⟨.zero,.zero,.w2,.w2,.one,.w,.w2,.w⟩
    (.node ⟨.zero,.zero,.w,.w2,.w2,.one,.w2,.w⟩
      (.node ⟨.zero,.zero,.w,.one,.zero,.zero,.zero,.zero⟩
        (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.w2,.zero⟩
          (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.zero,.one⟩
            (.node ⟨.zero,.zero,.one,.w2,.w,.w2,.w,.w2⟩ (.node ⟨.zero,.zero,.one,.w2,.w,.one,.zero,.zero⟩ (.node ⟨.zero,.zero,.one,.w2,.w,.zero,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.one,.zero⟩ (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.zero,.w2⟩ (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.zero,.zero,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.w,.zero,.zero,.w2,.w2,.w2⟩
            (.node ⟨.zero,.zero,.w,.zero,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.zero,.zero,.one,.w,.w⟩ (.node ⟨.zero,.zero,.w,.zero,.zero,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.zero,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.zero,.w2,.w2,.w,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.w,.w,.zero,.w2,.w,.zero⟩
          (.node ⟨.zero,.zero,.w,.one,.w2,.zero,.w,.w2⟩
            (.node ⟨.zero,.zero,.w,.one,.zero,.w2,.zero,.w2⟩ (.node ⟨.zero,.zero,.w,.one,.zero,.one,.one,.one⟩ (.node ⟨.zero,.zero,.w,.one,.zero,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w,.w,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.one,.w2,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.one,.w2,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.w,.zero,.w,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.w,.w2,.zero,.w2,.one,.one⟩
            (.node ⟨.zero,.zero,.w,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.w,.w2,.one,.w,.one⟩ (.node ⟨.zero,.zero,.w,.w,.one,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.w2,.zero,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w,.w2,.w,.w,.w2,.w⟩ (.node ⟨.zero,.zero,.w,.w2,.one,.one,.one,.zero⟩ (.node ⟨.zero,.zero,.w,.w2,.one,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w,.w2,.w2,.one,.w,.w2⟩ .leaf .leaf)))))
      (.node ⟨.zero,.zero,.w2,.one,.zero,.zero,.w,.w2⟩
        (.node ⟨.zero,.zero,.w2,.zero,.zero,.one,.zero,.zero⟩
          (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.zero,.w⟩
            (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w,.w2,.w2,.w2,.w,.w⟩ (.node ⟨.zero,.zero,.w,.w2,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.w,.zero⟩ (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.one,.zero⟩ (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.w2,.zero,.one,.zero,.zero,.zero⟩
            (.node ⟨.zero,.zero,.w2,.zero,.zero,.w,.w2,.w2⟩ (.node ⟨.zero,.zero,.w2,.zero,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.zero,.w2,.zero,.zero,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w2,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w2,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w2,.zero,.one,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.one,.zero,.zero,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.zero,.w2,.w,.zero,.zero,.w2,.w⟩
          (.node ⟨.zero,.zero,.w2,.one,.one,.w,.w2,.one⟩
            (.node ⟨.zero,.zero,.w2,.one,.one,.one,.w2,.w2⟩ (.node ⟨.zero,.zero,.w2,.one,.one,.one,.zero,.w⟩ (.node ⟨.zero,.zero,.w2,.one,.zero,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.one,.one,.w,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w2,.one,.w2,.w2,.one,.w2⟩ (.node ⟨.zero,.zero,.w2,.one,.w,.w,.w,.zero⟩ (.node ⟨.zero,.zero,.w2,.one,.w,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.zero,.w2,.w,.one,.w2,.zero,.zero⟩
            (.node ⟨.zero,.zero,.w2,.w,.one,.zero,.w2,.one⟩ (.node ⟨.zero,.zero,.w2,.w,.zero,.w,.w,.w⟩ (.node ⟨.zero,.zero,.w2,.w,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.w,.one,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.zero,.w2,.w2,.zero,.one,.w2,.zero⟩ (.node ⟨.zero,.zero,.w2,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w2,.w,.w2,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.zero,.w2,.w2,.zero,.w2,.one,.w2⟩ .leaf .leaf))))))
    (.node ⟨.zero,.one,.zero,.w,.one,.one,.one,.w2⟩
      (.node ⟨.zero,.one,.zero,.one,.zero,.zero,.zero,.zero⟩
        (.node ⟨.zero,.one,.zero,.zero,.zero,.w,.zero,.zero⟩
          (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.zero,.w2⟩
            (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.zero,.w2,.w2,.w,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.w2,.zero⟩ (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.w,.zero⟩ (.node ⟨.zero,.one,.zero,.zero,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.zero,.zero,.one,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.zero,.zero,.w,.zero,.one,.one⟩
            (.node ⟨.zero,.one,.zero,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.zero,.zero,.w2,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.zero,.zero,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.zero,.w,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.zero,.zero,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.zero,.w,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.zero,.w2,.w2,.w,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.zero,.zero⟩
          (.node ⟨.zero,.one,.zero,.one,.w,.one,.w,.one⟩
            (.node ⟨.zero,.one,.zero,.one,.one,.w,.w2,.w⟩ (.node ⟨.zero,.one,.zero,.one,.zero,.w2,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.one,.zero,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.one,.one,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.zero,.one,.w2,.one,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.one,.w2,.zero,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.one,.w,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.one,.w2,.w,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.w,.one⟩
            (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.zero,.w2⟩ (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.zero,.w⟩ (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.one,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.zero,.w,.zero,.w2,.w2,.zero⟩ (.node ⟨.zero,.one,.zero,.w,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.one,.w2,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.w,.one,.one,.zero,.w⟩ .leaf .leaf)))))
      (.node ⟨.zero,.one,.one,.zero,.w,.w,.w,.w2⟩
        (.node ⟨.zero,.one,.zero,.w2,.zero,.one,.w2,.w2⟩
          (.node ⟨.zero,.one,.zero,.w,.w,.w,.w2,.one⟩
            (.node ⟨.zero,.one,.zero,.w,.w,.one,.zero,.w2⟩ (.node ⟨.zero,.one,.zero,.w,.w,.zero,.one,.zero⟩ (.node ⟨.zero,.one,.zero,.w,.one,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.w,.w,.one,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.zero,.w,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.one,.zero,.w,.w2,.w,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.w,.w2,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.w2,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.zero,.w2,.w2,.w,.w,.zero⟩
            (.node ⟨.zero,.one,.zero,.w2,.one,.one,.w,.w2⟩ (.node ⟨.zero,.one,.zero,.w2,.one,.zero,.w,.zero⟩ (.node ⟨.zero,.one,.zero,.w2,.zero,.w,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.zero,.w2,.w,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.one,.zero,.one,.zero,.w,.zero⟩ (.node ⟨.zero,.one,.one,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.zero,.w2,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.zero,.w,.w,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.one,.one,.one,.w,.one,.one,.w2⟩
          (.node ⟨.zero,.one,.one,.one,.zero,.one,.w2,.w⟩
            (.node ⟨.zero,.one,.one,.zero,.w2,.w2,.w2,.one⟩ (.node ⟨.zero,.one,.one,.zero,.w2,.w2,.w,.zero⟩ (.node ⟨.zero,.one,.one,.zero,.w,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.one,.zero,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.one,.one,.one,.one,.w,.one⟩ (.node ⟨.zero,.one,.one,.one,.one,.zero,.w,.zero⟩ (.node ⟨.zero,.one,.one,.one,.zero,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.one,.one,.w2,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.one,.w,.w2,.w2,.one,.w⟩
            (.node ⟨.zero,.one,.one,.w,.one,.zero,.w,.zero⟩ (.node ⟨.zero,.one,.one,.w,.zero,.zero,.one,.one⟩ (.node ⟨.zero,.one,.one,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.w,.w2,.one,.one,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.one,.w2,.zero,.w2,.w2,.zero⟩ (.node ⟨.zero,.one,.one,.w2,.zero,.one,.w,.w⟩ (.node ⟨.zero,.one,.one,.w2,.zero,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.w2,.one,.zero,.zero,.zero⟩ .leaf .leaf)))))))

private def wt2TreeLLL : Tree := .node ⟨.zero,.zero,.one,.w2,.one,.zero,.w,.zero⟩ wt2TreeLLLL wt2TreeLLLR

private def wt2TreeLLRL : Tree :=
  (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.zero,.w⟩
    (.node ⟨.zero,.one,.w,.w,.zero,.w,.one,.w⟩
      (.node ⟨.zero,.one,.w,.zero,.w2,.zero,.w,.zero⟩
        (.node ⟨.zero,.one,.one,.w2,.w,.w2,.one,.zero⟩
          (.node ⟨.zero,.one,.one,.w2,.one,.zero,.w2,.zero⟩
            (.node ⟨.zero,.one,.one,.w2,.one,.zero,.w,.w⟩ (.node ⟨.zero,.one,.one,.w2,.one,.zero,.w,.one⟩ (.node ⟨.zero,.one,.one,.w2,.one,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.w2,.one,.zero,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.one,.w2,.one,.w2,.w,.zero⟩ (.node ⟨.zero,.one,.one,.w2,.one,.w,.w,.zero⟩ (.node ⟨.zero,.one,.one,.w2,.one,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.one,.w2,.w,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.w,.zero,.one,.one,.w2,.one⟩
            (.node ⟨.zero,.one,.w,.zero,.zero,.one,.w,.one⟩ (.node ⟨.zero,.one,.w,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.one,.w2,.w2,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.zero,.zero,.w2,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w,.zero,.w,.w,.w,.w⟩ (.node ⟨.zero,.one,.w,.zero,.w,.w,.one,.one⟩ (.node ⟨.zero,.one,.w,.zero,.one,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.zero,.w,.w2,.w,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.one,.w,.one,.zero,.w2,.zero,.zero⟩
          (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.w,.zero⟩
            (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.zero,.zero⟩ (.node ⟨.zero,.one,.w,.zero,.w2,.w,.w,.zero⟩ (.node ⟨.zero,.one,.w,.zero,.w2,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.w,.w2⟩ (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.w,.w⟩ (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.zero,.w2,.w2,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.w,.one,.w,.w2,.w,.w2⟩
            (.node ⟨.zero,.one,.w,.one,.w,.one,.w2,.w⟩ (.node ⟨.zero,.one,.w,.one,.w,.zero,.w2,.zero⟩ (.node ⟨.zero,.one,.w,.one,.one,.w2,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.one,.w,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w,.one,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.one,.w,.one,.w2,.w,.zero,.w⟩ (.node ⟨.zero,.one,.w,.one,.w2,.zero,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.one,.w2,.w2,.w,.zero⟩ .leaf .leaf)))))
      (.node ⟨.zero,.one,.w2,.zero,.w2,.w2,.w,.zero⟩
        (.node ⟨.zero,.one,.w,.w2,.w2,.w2,.w,.zero⟩
          (.node ⟨.zero,.one,.w,.w2,.zero,.w,.w,.w2⟩
            (.node ⟨.zero,.one,.w,.w,.w2,.w2,.w,.zero⟩ (.node ⟨.zero,.one,.w,.w,.one,.w,.w,.zero⟩ (.node ⟨.zero,.one,.w,.w,.zero,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.w2,.zero,.one,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w,.w2,.w,.zero,.one,.w⟩ (.node ⟨.zero,.one,.w,.w2,.one,.w,.one,.zero⟩ (.node ⟨.zero,.one,.w,.w2,.one,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w,.w2,.w,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.w2,.zero,.w,.zero,.one,.w2⟩
            (.node ⟨.zero,.one,.w2,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.one,.w2,.zero,.zero,.w2,.zero,.one⟩ (.node ⟨.zero,.one,.w2,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w2,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w2,.zero,.w2,.w,.zero,.zero⟩ (.node ⟨.zero,.one,.w2,.zero,.w,.one,.one,.w⟩ (.node ⟨.zero,.one,.w2,.zero,.w,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w2,.zero,.w2,.w,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.zero,.one,.w2,.w,.w,.zero,.one,.one⟩
          (.node ⟨.zero,.one,.w2,.one,.w2,.one,.one,.w2⟩
            (.node ⟨.zero,.one,.w2,.one,.one,.zero,.w,.w2⟩ (.node ⟨.zero,.one,.w2,.one,.zero,.w,.w,.zero⟩ (.node ⟨.zero,.one,.w2,.one,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w2,.one,.w,.zero,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.one,.w2,.w,.one,.zero,.w,.one⟩ (.node ⟨.zero,.one,.w2,.w,.one,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.w2,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w2,.w,.one,.w2,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.zero,.one,.w2,.w2,.zero,.w2,.w2,.one⟩
            (.node ⟨.zero,.one,.w2,.w2,.zero,.one,.w2,.w⟩ (.node ⟨.zero,.one,.w2,.w2,.zero,.one,.zero,.zero⟩ (.node ⟨.zero,.one,.w2,.w,.w2,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.one,.w2,.w2,.zero,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.one,.w2,.w2,.w2,.w2,.w2,.w2⟩ (.node ⟨.zero,.one,.w2,.w2,.one,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.zero,.one⟩ .leaf .leaf))))))
    (.node ⟨.zero,.w,.zero,.w,.w2,.w,.w2,.w⟩
      (.node ⟨.zero,.w,.zero,.one,.one,.w2,.w2,.zero⟩
        (.node ⟨.zero,.w,.zero,.zero,.one,.one,.zero,.w⟩
          (.node ⟨.zero,.w,.zero,.zero,.zero,.one,.zero,.zero⟩
            (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.w,.zero⟩ (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.one,.zero⟩ (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.zero,.zero,.w2,.w,.w2⟩ (.node ⟨.zero,.w,.zero,.zero,.zero,.w2,.zero,.zero⟩ (.node ⟨.zero,.w,.zero,.zero,.zero,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.zero,.one,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.zero,.zero,.w2,.one,.zero,.one⟩
            (.node ⟨.zero,.w,.zero,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.w,.zero,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.zero,.w,.zero,.zero,.one,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.zero,.w2,.zero,.w,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.one,.zero,.w2,.one,.w⟩ (.node ⟨.zero,.w,.zero,.one,.zero,.w,.one,.one⟩ (.node ⟨.zero,.w,.zero,.one,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.one,.one,.one,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.zero,.w,.zero,.w,.one,.one,.zero,.w⟩
          (.node ⟨.zero,.w,.zero,.w,.zero,.one,.zero,.w⟩
            (.node ⟨.zero,.w,.zero,.one,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.w,.zero,.one,.w,.w,.w2,.one⟩ (.node ⟨.zero,.w,.zero,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.w,.one,.one,.zero,.zero⟩ (.node ⟨.zero,.w,.zero,.w,.one,.zero,.zero,.w⟩ (.node ⟨.zero,.w,.zero,.w,.zero,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w,.one,.one,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.zero,.w,.one,.w,.zero,.w⟩
            (.node ⟨.zero,.w,.zero,.w,.one,.one,.w,.w⟩ (.node ⟨.zero,.w,.zero,.w,.one,.one,.one,.w⟩ (.node ⟨.zero,.w,.zero,.w,.one,.one,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w,.one,.one,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.w,.w,.w2,.one,.w2⟩ (.node ⟨.zero,.w,.zero,.w,.w,.one,.zero,.w⟩ (.node ⟨.zero,.w,.zero,.w,.one,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w,.w2,.one,.zero,.w⟩ .leaf .leaf)))))
      (.node ⟨.zero,.w,.one,.zero,.w2,.zero,.w,.one⟩
        (.node ⟨.zero,.w,.zero,.w2,.w2,.w,.zero,.one⟩
          (.node ⟨.zero,.w,.zero,.w2,.one,.w2,.zero,.zero⟩
            (.node ⟨.zero,.w,.zero,.w2,.one,.zero,.w2,.w2⟩ (.node ⟨.zero,.w,.zero,.w2,.zero,.one,.one,.zero⟩ (.node ⟨.zero,.w,.zero,.w2,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w2,.one,.one,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.zero,.w2,.w,.w2,.w,.w2⟩ (.node ⟨.zero,.w,.zero,.w2,.w,.w,.w,.one⟩ (.node ⟨.zero,.w,.zero,.w2,.w,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.zero,.w2,.w2,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.one,.zero,.one,.one,.w2,.zero⟩
            (.node ⟨.zero,.w,.one,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.w,.zero,.w2,.w2,.w2,.one,.w⟩ (.node ⟨.zero,.w,.zero,.w2,.w2,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.zero,.zero,.one,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.one,.zero,.w,.w,.one,.zero⟩ (.node ⟨.zero,.w,.one,.zero,.one,.w2,.w,.one⟩ (.node ⟨.zero,.w,.one,.zero,.one,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.zero,.w2,.zero,.zero,.w2⟩ .leaf .leaf))))
        (.node ⟨.zero,.w,.one,.w,.zero,.w2,.w2,.zero⟩
          (.node ⟨.zero,.w,.one,.one,.zero,.w,.one,.w2⟩
            (.node ⟨.zero,.w,.one,.one,.zero,.one,.one,.w⟩ (.node ⟨.zero,.w,.one,.zero,.w2,.w,.w,.w2⟩ (.node ⟨.zero,.w,.one,.zero,.w2,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.one,.zero,.w,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.one,.one,.w,.zero,.w2,.zero⟩ (.node ⟨.zero,.w,.one,.one,.one,.one,.one,.one⟩ (.node ⟨.zero,.w,.one,.one,.zero,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.w,.zero,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.one,.w2,.one,.zero,.w,.zero⟩
            (.node ⟨.zero,.w,.one,.w,.w,.zero,.w2,.one⟩ (.node ⟨.zero,.w,.one,.w,.one,.w,.w,.one⟩ (.node ⟨.zero,.w,.one,.w,.one,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.w,.w2,.zero,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.one,.w2,.w,.one,.zero,.w2⟩ (.node ⟨.zero,.w,.one,.w2,.w,.zero,.w2,.w⟩ (.node ⟨.zero,.w,.one,.w2,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.one,.w2,.w2,.zero,.w,.w⟩ .leaf .leaf)))))))

private def wt2TreeLLRR : Tree :=
  (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.w2,.zero⟩
    (.node ⟨.zero,.w,.w2,.zero,.one,.one,.one,.zero⟩
      (.node ⟨.zero,.w,.w,.one,.w,.w2,.w2,.zero⟩
        (.node ⟨.zero,.w,.w,.one,.one,.zero,.w2,.zero⟩
          (.node ⟨.zero,.w,.w,.zero,.w2,.w2,.w,.zero⟩
            (.node ⟨.zero,.w,.w,.zero,.w,.zero,.w2,.zero⟩ (.node ⟨.zero,.w,.w,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w,.zero,.one,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.zero,.w2,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w,.one,.zero,.one,.one,.zero⟩ (.node ⟨.zero,.w,.w,.one,.zero,.zero,.w2,.zero⟩ (.node ⟨.zero,.w,.w,.zero,.w2,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.one,.zero,.w,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.w,.one,.w,.zero,.w2,.one⟩
            (.node ⟨.zero,.w,.w,.one,.w,.zero,.w,.zero⟩ (.node ⟨.zero,.w,.w,.one,.w,.zero,.one,.zero⟩ (.node ⟨.zero,.w,.w,.one,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w,.one,.w,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w,.one,.w,.zero,.w2,.w2⟩ (.node ⟨.zero,.w,.w,.one,.w,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.one,.w,.w,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.w,.w,.w,.w2,.w,.w,.one⟩
          (.node ⟨.zero,.w,.w,.w,.zero,.w,.one,.w2⟩
            (.node ⟨.zero,.w,.w,.w,.zero,.zero,.zero,.w2⟩ (.node ⟨.zero,.w,.w,.one,.w2,.one,.w,.zero⟩ (.node ⟨.zero,.w,.w,.one,.w2,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.w,.zero,.one,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w,.w,.w,.one,.w,.zero⟩ (.node ⟨.zero,.w,.w,.w,.w,.zero,.w2,.zero⟩ (.node ⟨.zero,.w,.w,.w,.one,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.w,.w,.w,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.w2,.zero,.zero,.zero,.zero,.zero⟩
            (.node ⟨.zero,.w,.w,.w2,.one,.w,.w,.w⟩ (.node ⟨.zero,.w,.w,.w2,.one,.one,.w,.w2⟩ (.node ⟨.zero,.w,.w,.w2,.zero,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w,.w2,.w,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w2,.zero,.one,.zero,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.zero,.zero,.w,.w2,.w⟩ (.node ⟨.zero,.w,.w2,.zero,.zero,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.zero,.one,.one,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.zero,.w,.w2,.w,.zero,.one,.zero,.zero⟩
        (.node ⟨.zero,.w,.w2,.zero,.w2,.one,.w2,.zero⟩
          (.node ⟨.zero,.w,.w2,.zero,.one,.one,.w2,.w2⟩
            (.node ⟨.zero,.w,.w2,.zero,.one,.one,.w2,.one⟩ (.node ⟨.zero,.w,.w2,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.zero,.one,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.zero,.one,.one,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w2,.zero,.w,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.zero,.one,.w2,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.zero,.one,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.zero,.w,.w,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.zero,.w,.w2,.one,.one,.one,.w2,.zero⟩
            (.node ⟨.zero,.w,.w2,.one,.zero,.w,.w,.one⟩ (.node ⟨.zero,.w,.w2,.zero,.w2,.w2,.w2,.w2⟩ (.node ⟨.zero,.w,.w2,.zero,.w2,.w2,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.one,.zero,.w2,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w2,.one,.w2,.zero,.w,.w2⟩ (.node ⟨.zero,.w,.w2,.one,.w,.w2,.w,.zero⟩ (.node ⟨.zero,.w,.w2,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.one,.w2,.one,.w,.one⟩ .leaf .leaf))))
        (.node ⟨.zero,.w,.w2,.w2,.zero,.w2,.one,.one⟩
          (.node ⟨.zero,.w,.w2,.w,.w,.one,.w,.w2⟩
            (.node ⟨.zero,.w,.w2,.w,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.w,.one,.one,.zero,.w⟩ (.node ⟨.zero,.w,.w2,.w,.one,.zero,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.w,.one,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.w,.w2,.w,.w2,.w,.one,.w2⟩ (.node ⟨.zero,.w,.w2,.w,.w2,.one,.w2,.one⟩ (.node ⟨.zero,.w,.w2,.w,.w2,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w,.w2,.w,.w2,.w2,.w,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.zero,.one⟩
            (.node ⟨.zero,.w,.w2,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.w2,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.w,.w2,.w2,.zero,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.one,.zero⟩ (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.zero,.zero,.zero,.w,.zero⟩ .leaf .leaf))))))
    (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.zero,.one⟩
      (.node ⟨.zero,.w2,.zero,.one,.w,.w,.zero,.w2⟩
        (.node ⟨.zero,.w2,.zero,.zero,.w,.w,.one,.zero⟩
          (.node ⟨.zero,.w2,.zero,.zero,.one,.zero,.zero,.zero⟩
            (.node ⟨.zero,.w2,.zero,.zero,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.w2,.zero,.zero,.zero,.one,.w2,.one⟩ (.node ⟨.zero,.w2,.zero,.zero,.zero,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.zero,.w2,.zero,.zero,.one,.w,.zero,.w⟩ (.node ⟨.zero,.w2,.zero,.zero,.one,.zero,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.zero,.w,.w,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.zero,.one,.one,.one,.w,.w2⟩
            (.node ⟨.zero,.w2,.zero,.one,.zero,.w,.w,.zero⟩ (.node ⟨.zero,.w2,.zero,.one,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.w2,.zero,.zero,.w2,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.one,.one,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.one,.w,.zero,.one,.one⟩ (.node ⟨.zero,.w2,.zero,.one,.one,.w2,.one,.zero⟩ (.node ⟨.zero,.w2,.zero,.one,.one,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.one,.w,.one,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.w2,.zero,.w,.w2,.zero,.one,.zero⟩
          (.node ⟨.zero,.w2,.zero,.w,.zero,.one,.w,.w2⟩
            (.node ⟨.zero,.w2,.zero,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.zero,.w2,.zero,.one,.w2,.w2,.zero,.one⟩ (.node ⟨.zero,.w2,.zero,.one,.w2,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.w,.w,.one,.one,.zero⟩ (.node ⟨.zero,.w2,.zero,.w,.one,.one,.zero,.w⟩ (.node ⟨.zero,.w2,.zero,.w,.zero,.w2,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.w,.w,.w,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.zero,.w2,.one,.w,.zero,.w2⟩
            (.node ⟨.zero,.w2,.zero,.w2,.zero,.w,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.w2,.zero,.w,.w2,.w2,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.w2,.zero,.w2,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.w2,.w,.one,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.w,.zero,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.one,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.zero,.w2,.one,.zero,.w,.w,.one,.w⟩
        (.node ⟨.zero,.w2,.one,.zero,.zero,.w,.one,.zero⟩
          (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.w2,.w2⟩
            (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.one,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.zero,.w2,.w,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.zero,.w2,.w2,.w,.zero,.w2⟩ (.node ⟨.zero,.w2,.zero,.w2,.w2,.one,.w,.one⟩ (.node ⟨.zero,.w2,.zero,.w2,.w,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.one,.zero,.w,.zero,.one,.zero⟩
            (.node ⟨.zero,.w2,.one,.zero,.one,.one,.w2,.w2⟩ (.node ⟨.zero,.w2,.one,.zero,.one,.one,.one,.one⟩ (.node ⟨.zero,.w2,.one,.zero,.zero,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.zero,.one,.w,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.one,.zero,.w,.w,.one,.zero⟩ (.node ⟨.zero,.w2,.one,.zero,.w,.w,.zero,.zero⟩ (.node ⟨.zero,.w2,.one,.zero,.w,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.zero,.w,.w,.one,.one⟩ .leaf .leaf))))
        (.node ⟨.zero,.w2,.one,.one,.w2,.one,.one,.zero⟩
          (.node ⟨.zero,.w2,.one,.zero,.w2,.w,.one,.zero⟩
            (.node ⟨.zero,.w2,.one,.zero,.w,.w,.w2,.zero⟩ (.node ⟨.zero,.w2,.one,.zero,.w,.w,.w,.zero⟩ (.node ⟨.zero,.w2,.one,.zero,.w,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.zero,.w,.w2,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.one,.one,.zero,.one,.w2,.one⟩ (.node ⟨.zero,.w2,.one,.one,.zero,.one,.w,.w⟩ (.node ⟨.zero,.w2,.one,.zero,.w2,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.one,.w,.w,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.one,.w,.w,.w,.one,.zero⟩
            (.node ⟨.zero,.w2,.one,.w,.one,.zero,.w2,.one⟩ (.node ⟨.zero,.w2,.one,.w,.zero,.w2,.w2,.w⟩ (.node ⟨.zero,.w2,.one,.w,.zero,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.w,.one,.w,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.one,.w2,.zero,.w,.zero,.zero⟩ (.node ⟨.zero,.w2,.one,.w,.w2,.one,.w2,.zero⟩ (.node ⟨.zero,.w2,.one,.w,.w2,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.w2,.one,.zero,.w,.zero⟩ .leaf .leaf)))))))

private def wt2TreeLLR : Tree := .node ⟨.zero,.w,.w,.zero,.zero,.zero,.zero,.zero⟩ wt2TreeLLRL wt2TreeLLRR

private def wt2TreeLL : Tree := .node ⟨.zero,.one,.one,.w2,.one,.zero,.one,.zero⟩ wt2TreeLLL wt2TreeLLR

private def wt2TreeLRLL : Tree :=
  (.node ⟨.one,.zero,.zero,.zero,.one,.zero,.zero,.zero⟩
    (.node ⟨.zero,.w2,.w2,.zero,.w,.w,.w,.w2⟩
      (.node ⟨.zero,.w2,.w,.one,.w2,.zero,.zero,.zero⟩
        (.node ⟨.zero,.w2,.w,.zero,.one,.zero,.zero,.one⟩
          (.node ⟨.zero,.w2,.one,.w2,.w,.w,.zero,.w2⟩
            (.node ⟨.zero,.w2,.one,.w2,.w,.zero,.w2,.one⟩ (.node ⟨.zero,.w2,.one,.w2,.one,.w2,.w,.one⟩ (.node ⟨.zero,.w2,.one,.w2,.one,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.one,.w2,.w,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.zero,.w2,.one,.w2,.w2,.w,.w2,.one⟩ (.node ⟨.zero,.w2,.one,.w2,.w,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.zero,.zero,.w,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.w,.zero,.w,.one,.w2,.w⟩
            (.node ⟨.zero,.w2,.w,.zero,.one,.w2,.w2,.one⟩ (.node ⟨.zero,.w2,.w,.zero,.one,.w2,.zero,.zero⟩ (.node ⟨.zero,.w2,.w,.zero,.one,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.zero,.w,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w,.one,.one,.zero,.w2,.w2⟩ (.node ⟨.zero,.w2,.w,.zero,.w2,.w2,.w,.zero⟩ (.node ⟨.zero,.w2,.w,.zero,.w,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.zero,.w2,.w,.w2,.zero,.one,.one,.zero⟩
          (.node ⟨.zero,.w2,.w,.w,.zero,.w2,.zero,.zero⟩
            (.node ⟨.zero,.w2,.w,.w,.zero,.one,.w2,.one⟩ (.node ⟨.zero,.w2,.w,.one,.w2,.w,.zero,.one⟩ (.node ⟨.zero,.w2,.w,.one,.w2,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.w,.zero,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w,.w,.w2,.zero,.one,.zero⟩ (.node ⟨.zero,.w2,.w,.w,.w,.w,.w,.w⟩ (.node ⟨.zero,.w2,.w,.w,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.w2,.zero,.zero,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.w2,.zero,.zero,.zero,.zero,.zero⟩
            (.node ⟨.zero,.w2,.w,.w2,.w,.w2,.w2,.w⟩ (.node ⟨.zero,.w2,.w,.w2,.w,.w,.zero,.w2⟩ (.node ⟨.zero,.w2,.w,.w2,.one,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w,.w2,.w2,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w2,.zero,.one,.w,.zero,.zero⟩ (.node ⟨.zero,.w2,.w2,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.zero,.w2,.w2,.zero,.one,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.zero,.w,.w,.one,.zero⟩ .leaf .leaf)))))
      (.node ⟨.zero,.w2,.w2,.w,.w2,.w,.one,.zero⟩
        (.node ⟨.zero,.w2,.w2,.w,.one,.w,.w2,.zero⟩
          (.node ⟨.zero,.w2,.w2,.one,.w2,.zero,.one,.zero⟩
            (.node ⟨.zero,.w2,.w2,.one,.w,.w,.w2,.one⟩ (.node ⟨.zero,.w2,.w2,.one,.zero,.zero,.w2,.w2⟩ (.node ⟨.zero,.w2,.w2,.zero,.w2,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.one,.w,.w2,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w2,.w,.zero,.w2,.one,.one⟩ (.node ⟨.zero,.w2,.w2,.w,.zero,.w,.w,.zero⟩ (.node ⟨.zero,.w2,.w2,.w,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.w,.one,.zero,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.one,.w⟩
            (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.one,.zero⟩ (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.zero,.zero⟩ (.node ⟨.zero,.w2,.w2,.w,.w,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.one,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.w2,.zero⟩ (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.w,.zero⟩ (.node ⟨.zero,.w2,.w2,.w,.w2,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.w,.w2,.one,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩
          (.node ⟨.zero,.w2,.w2,.w2,.one,.w2,.w2,.w⟩
            (.node ⟨.zero,.w2,.w2,.w2,.zero,.w,.w,.w2⟩ (.node ⟨.zero,.w2,.w2,.w2,.zero,.zero,.zero,.one⟩ (.node ⟨.zero,.w2,.w2,.w,.w2,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.w2,.zero,.w2,.w,.one⟩ .leaf .leaf))
            (.node ⟨.zero,.w2,.w2,.w2,.w2,.w,.w2,.zero⟩ (.node ⟨.zero,.w2,.w2,.w2,.w2,.zero,.one,.zero⟩ (.node ⟨.zero,.w2,.w2,.w2,.w,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.zero,.w2,.w2,.w2,.w2,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.w,.zero⟩
            (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.zero,.w2⟩ (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.zero,.w⟩ (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.zero,.zero,.zero,.w,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.zero,.zero,.one,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))))))
    (.node ⟨.one,.zero,.zero,.w2,.w2,.w,.zero,.w2⟩
      (.node ⟨.one,.zero,.zero,.one,.w2,.w,.one,.w2⟩
        (.node ⟨.one,.zero,.zero,.one,.zero,.w,.zero,.w2⟩
          (.node ⟨.one,.zero,.zero,.zero,.w2,.zero,.zero,.zero⟩
            (.node ⟨.one,.zero,.zero,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.zero,.one,.w2,.w,.w⟩ (.node ⟨.one,.zero,.zero,.zero,.one,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.zero,.w,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.zero,.one,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.zero,.w2,.w,.zero,.w2⟩ (.node ⟨.one,.zero,.zero,.zero,.w2,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.one,.zero,.zero,.w2,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.zero,.one,.w2,.one,.zero,.w2⟩
            (.node ⟨.one,.zero,.zero,.one,.w,.w,.zero,.w2⟩ (.node ⟨.one,.zero,.zero,.one,.one,.w2,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.one,.one,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.one,.w2,.zero,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.zero,.one,.w2,.w,.zero,.w⟩ (.node ⟨.one,.zero,.zero,.one,.w2,.w,.zero,.one⟩ (.node ⟨.one,.zero,.zero,.one,.w2,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.one,.w2,.w,.zero,.w2⟩ .leaf .leaf))))
        (.node ⟨.one,.zero,.zero,.w,.one,.w2,.zero,.one⟩
          (.node ⟨.one,.zero,.zero,.w,.zero,.zero,.zero,.zero⟩
            (.node ⟨.one,.zero,.zero,.one,.w2,.w2,.zero,.w2⟩ (.node ⟨.one,.zero,.zero,.one,.w2,.w,.w2,.w2⟩ (.node ⟨.one,.zero,.zero,.one,.w2,.w,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.one,.w2,.w2,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.zero,.w,.one,.one,.one,.w⟩ (.node ⟨.one,.zero,.zero,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.one,.zero,.zero,.w,.zero,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.w,.one,.one,.w2,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.zero,.w2,.one,.zero,.w2,.one⟩
            (.node ⟨.one,.zero,.zero,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.zero,.zero,.w,.w2,.w,.zero,.w2⟩ (.node ⟨.one,.zero,.zero,.w,.w2,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.w2,.zero,.w,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.zero,.w2,.w,.one,.zero,.w⟩ (.node ⟨.one,.zero,.zero,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.one,.zero,.zero,.w2,.one,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.zero,.w2,.w2,.one,.w,.one⟩ .leaf .leaf)))))
      (.node ⟨.one,.zero,.one,.w,.zero,.w,.zero,.w⟩
        (.node ⟨.one,.zero,.one,.one,.zero,.one,.w2,.w⟩
          (.node ⟨.one,.zero,.one,.zero,.w,.w2,.w2,.w2⟩
            (.node ⟨.one,.zero,.one,.zero,.zero,.w,.zero,.w⟩ (.node ⟨.one,.zero,.one,.zero,.zero,.zero,.w2,.w⟩ (.node ⟨.one,.zero,.one,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.zero,.one,.w2,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.one,.zero,.w2,.w,.w2,.w2⟩ (.node ⟨.one,.zero,.one,.zero,.w2,.w,.one,.w⟩ (.node ⟨.one,.zero,.one,.zero,.w2,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.zero,.w2,.w2,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.one,.one,.w,.w,.zero,.one⟩
            (.node ⟨.one,.zero,.one,.one,.one,.one,.w,.w⟩ (.node ⟨.one,.zero,.one,.one,.zero,.w,.one,.zero⟩ (.node ⟨.one,.zero,.one,.one,.zero,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.one,.w,.one,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.one,.one,.w2,.w,.zero,.w2⟩ (.node ⟨.one,.zero,.one,.one,.w2,.one,.one,.zero⟩ (.node ⟨.one,.zero,.one,.one,.w2,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.one,.w2,.w2,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.zero,.one,.w2,.zero,.w,.zero,.zero⟩
          (.node ⟨.one,.zero,.one,.w,.w,.w2,.one,.one⟩
            (.node ⟨.one,.zero,.one,.w,.one,.w2,.one,.w2⟩ (.node ⟨.one,.zero,.one,.w,.one,.w,.w2,.w⟩ (.node ⟨.one,.zero,.one,.w,.zero,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.w,.w,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.one,.w2,.zero,.zero,.zero,.w⟩ (.node ⟨.one,.zero,.one,.w,.w2,.w,.w,.w⟩ (.node ⟨.one,.zero,.one,.w,.w2,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.w2,.zero,.one,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.one,.w2,.zero,.w,.w,.w⟩
            (.node ⟨.one,.zero,.one,.w2,.zero,.w,.zero,.w2⟩ (.node ⟨.one,.zero,.one,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.one,.zero,.one,.w2,.zero,.w,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.w2,.zero,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.one,.w2,.zero,.w2,.one,.one⟩ (.node ⟨.one,.zero,.one,.w2,.zero,.w2,.zero,.w⟩ (.node ⟨.one,.zero,.one,.w2,.zero,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.w2,.one,.one,.one,.one⟩ .leaf .leaf)))))))

private def wt2TreeLRLR : Tree :=
  (.node ⟨.one,.one,.zero,.one,.w2,.w,.zero,.w2⟩
    (.node ⟨.one,.zero,.w,.w2,.zero,.w2,.w,.zero⟩
      (.node ⟨.one,.zero,.w,.one,.w,.w2,.one,.zero⟩
        (.node ⟨.one,.zero,.w,.zero,.zero,.w2,.w,.zero⟩
          (.node ⟨.one,.zero,.one,.w2,.w2,.one,.zero,.w2⟩
            (.node ⟨.one,.zero,.one,.w2,.w,.w,.zero,.w⟩ (.node ⟨.one,.zero,.one,.w2,.one,.w2,.w2,.one⟩ (.node ⟨.one,.zero,.one,.w2,.one,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.one,.w2,.w2,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.zero,.one,.w2,.w2,.w2,.w2,.w⟩ (.node ⟨.one,.zero,.one,.w2,.w2,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.zero,.zero,.w,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.w,.zero,.w2,.zero,.w,.one⟩
            (.node ⟨.one,.zero,.w,.zero,.w,.w,.w,.w⟩ (.node ⟨.one,.zero,.w,.zero,.w,.one,.w2,.w2⟩ (.node ⟨.one,.zero,.w,.zero,.w,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.zero,.w,.w2,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w,.one,.w,.zero,.w2,.w⟩ (.node ⟨.one,.zero,.w,.one,.zero,.w2,.w,.zero⟩ (.node ⟨.one,.zero,.w,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.one,.w,.w,.one,.w⟩ .leaf .leaf))))
        (.node ⟨.one,.zero,.w,.w,.zero,.w2,.w,.w2⟩
          (.node ⟨.one,.zero,.w,.w,.zero,.w2,.zero,.zero⟩
            (.node ⟨.one,.zero,.w,.w,.zero,.one,.w,.zero⟩ (.node ⟨.one,.zero,.w,.w,.zero,.zero,.w,.zero⟩ (.node ⟨.one,.zero,.w,.one,.w2,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.w,.zero,.w,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w,.w,.zero,.w2,.w,.one⟩ (.node ⟨.one,.zero,.w,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.one,.zero,.w,.w,.zero,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.w,.zero,.w2,.w,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.w,.w,.w,.w2,.w,.zero⟩
            (.node ⟨.one,.zero,.w,.w,.one,.w2,.w,.zero⟩ (.node ⟨.one,.zero,.w,.w,.one,.zero,.w2,.zero⟩ (.node ⟨.one,.zero,.w,.w,.zero,.w2,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.w,.w,.w,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w,.w2,.zero,.one,.zero,.zero⟩ (.node ⟨.one,.zero,.w,.w,.w2,.w2,.w,.zero⟩ (.node ⟨.one,.zero,.w,.w,.w2,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w,.w2,.zero,.w,.zero,.w⟩ .leaf .leaf)))))
      (.node ⟨.one,.zero,.w2,.w,.zero,.w2,.w,.zero⟩
        (.node ⟨.one,.zero,.w2,.one,.zero,.one,.w,.w2⟩
          (.node ⟨.one,.zero,.w2,.zero,.one,.w,.zero,.zero⟩
            (.node ⟨.one,.zero,.w2,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.zero,.w,.w2,.w2,.one,.zero,.one⟩ (.node ⟨.one,.zero,.w,.w2,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w2,.zero,.zero,.one,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w2,.zero,.w2,.w2,.one,.one⟩ (.node ⟨.one,.zero,.w2,.zero,.w,.zero,.w2,.w⟩ (.node ⟨.one,.zero,.w2,.zero,.w,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w2,.one,.zero,.zero,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.zero,.w2,.one,.w2,.w,.one,.w⟩
            (.node ⟨.one,.zero,.w2,.one,.w,.w2,.zero,.w2⟩ (.node ⟨.one,.zero,.w2,.one,.one,.zero,.w2,.w2⟩ (.node ⟨.one,.zero,.w2,.one,.zero,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w2,.one,.w2,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.zero,.w2,.w,.zero,.w,.zero,.zero⟩ (.node ⟨.one,.zero,.w2,.w,.zero,.one,.zero,.one⟩ (.node ⟨.one,.zero,.w2,.one,.w2,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w2,.w,.zero,.w2,.one,.one⟩ .leaf .leaf))))
        (.node ⟨.one,.one,.zero,.zero,.w2,.zero,.zero,.w⟩
          (.node ⟨.one,.zero,.w2,.w2,.w2,.w2,.w2,.w2⟩
            (.node ⟨.one,.zero,.w2,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.one,.zero,.w2,.w2,.zero,.one,.w2,.zero⟩ (.node ⟨.one,.zero,.w2,.w,.w2,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.zero,.w2,.w2,.zero,.w2,.w,.w⟩ .leaf .leaf))
            (.node ⟨.one,.one,.zero,.zero,.one,.w,.one,.w2⟩ (.node ⟨.one,.one,.zero,.zero,.zero,.one,.zero,.w⟩ (.node ⟨.one,.one,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.zero,.zero,.one,.w,.w,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.zero,.one,.one,.w,.w2,.w⟩
            (.node ⟨.one,.one,.zero,.one,.zero,.w,.one,.one⟩ (.node ⟨.one,.one,.zero,.one,.zero,.one,.w2,.w⟩ (.node ⟨.one,.one,.zero,.one,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.zero,.one,.zero,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.one,.zero,.one,.w,.w,.w2,.w2⟩ (.node ⟨.one,.one,.zero,.one,.w,.one,.w,.one⟩ (.node ⟨.one,.one,.zero,.one,.w,.zero,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.zero,.one,.w2,.zero,.one,.one⟩ .leaf .leaf))))))
    (.node ⟨.one,.one,.one,.w,.zero,.one,.w2,.w⟩
      (.node ⟨.one,.one,.one,.zero,.w2,.zero,.zero,.w2⟩
        (.node ⟨.one,.one,.zero,.w2,.w,.one,.w2,.w⟩
          (.node ⟨.one,.one,.zero,.w,.one,.one,.one,.w2⟩
            (.node ⟨.one,.one,.zero,.w,.zero,.zero,.w,.w2⟩ (.node ⟨.one,.one,.zero,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.one,.one,.zero,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.zero,.w,.zero,.w,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.one,.zero,.w,.w2,.w2,.w2,.zero⟩ (.node ⟨.one,.one,.zero,.w,.w2,.zero,.zero,.zero⟩ (.node ⟨.one,.one,.zero,.w,.w,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.zero,.w2,.one,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.one,.zero,.zero,.w2,.w2,.zero⟩
            (.node ⟨.one,.one,.one,.zero,.zero,.one,.w2,.w⟩ (.node ⟨.one,.one,.zero,.w2,.w2,.one,.w,.one⟩ (.node ⟨.one,.one,.zero,.w2,.w,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.zero,.zero,.w,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.one,.one,.one,.zero,.one,.w2,.w2,.w2⟩ (.node ⟨.one,.one,.one,.zero,.one,.w2,.w,.one⟩ (.node ⟨.one,.one,.one,.zero,.one,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.zero,.w,.w2,.w2,.one⟩ .leaf .leaf))))
        (.node ⟨.one,.one,.one,.one,.zero,.w,.w2,.w⟩
          (.node ⟨.one,.one,.one,.one,.zero,.one,.w,.w⟩
            (.node ⟨.one,.one,.one,.one,.zero,.one,.zero,.w⟩ (.node ⟨.one,.one,.one,.one,.zero,.zero,.w2,.w⟩ (.node ⟨.one,.one,.one,.one,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.one,.zero,.one,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.one,.one,.one,.zero,.one,.w2,.w⟩ (.node ⟨.one,.one,.one,.one,.zero,.one,.w2,.one⟩ (.node ⟨.one,.one,.one,.one,.zero,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.one,.zero,.one,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.one,.one,.w,.one,.w2,.w⟩
            (.node ⟨.one,.one,.one,.one,.w,.one,.one,.w2⟩ (.node ⟨.one,.one,.one,.one,.one,.one,.w2,.w⟩ (.node ⟨.one,.one,.one,.one,.zero,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.one,.w,.one,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.one,.one,.one,.w2,.one,.one,.zero⟩ (.node ⟨.one,.one,.one,.one,.w,.w2,.zero,.one⟩ (.node ⟨.one,.one,.one,.one,.w,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.one,.w2,.one,.w2,.w⟩ .leaf .leaf)))))
      (.node ⟨.one,.one,.w,.one,.zero,.w2,.zero,.one⟩
        (.node ⟨.one,.one,.one,.w2,.w2,.w,.one,.w⟩
          (.node ⟨.one,.one,.one,.w2,.zero,.w,.zero,.w⟩
            (.node ⟨.one,.one,.one,.w,.w2,.one,.zero,.w2⟩ (.node ⟨.one,.one,.one,.w,.w,.w,.w,.w2⟩ (.node ⟨.one,.one,.one,.w,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.w2,.zero,.one,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.one,.one,.w2,.one,.w2,.zero,.w2⟩ (.node ⟨.one,.one,.one,.w2,.one,.w,.zero,.zero⟩ (.node ⟨.one,.one,.one,.w2,.one,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.one,.w2,.w,.zero,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.w,.zero,.w2,.w2,.w,.zero⟩
            (.node ⟨.one,.one,.w,.zero,.zero,.w,.one,.one⟩ (.node ⟨.one,.one,.w,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.one,.one,.one,.w2,.w2,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w,.zero,.one,.w2,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w,.one,.zero,.one,.w,.w2⟩ (.node ⟨.one,.one,.w,.one,.zero,.one,.one,.one⟩ (.node ⟨.one,.one,.w,.one,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w,.one,.zero,.one,.w2,.w⟩ .leaf .leaf))))
        (.node ⟨.one,.one,.w,.w,.w,.zero,.w,.w2⟩
          (.node ⟨.one,.one,.w,.w,.zero,.w2,.zero,.w⟩
            (.node ⟨.one,.one,.w,.one,.w2,.w2,.w,.w⟩ (.node ⟨.one,.one,.w,.one,.w,.zero,.w,.zero⟩ (.node ⟨.one,.one,.w,.one,.one,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w,.w,.zero,.zero,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w,.w,.one,.w,.w,.zero⟩ (.node ⟨.one,.one,.w,.w,.one,.one,.one,.one⟩ (.node ⟨.one,.one,.w,.w,.zero,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w,.w,.one,.w2,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.w,.w2,.one,.w,.w2,.zero⟩
            (.node ⟨.one,.one,.w,.w,.w2,.w2,.one,.w⟩ (.node ⟨.one,.one,.w,.w,.w2,.w,.w,.one⟩ (.node ⟨.one,.one,.w,.w,.w,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w,.w,.w2,.w2,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w,.w2,.w2,.w,.w,.zero⟩ (.node ⟨.one,.one,.w,.w2,.w2,.zero,.w,.one⟩ (.node ⟨.one,.one,.w,.w2,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.zero,.zero,.zero,.one,.zero⟩ .leaf .leaf)))))))

private def wt2TreeLRL : Tree := .node ⟨.one,.zero,.one,.w2,.one,.w,.zero,.w⟩ wt2TreeLRLL wt2TreeLRLR

private def wt2TreeLRRL : Tree :=
  (.node ⟨.one,.w,.one,.zero,.w2,.zero,.zero,.w⟩
    (.node ⟨.one,.w,.zero,.zero,.w,.one,.w2,.w2⟩
      (.node ⟨.one,.one,.w2,.one,.w,.zero,.one,.zero⟩
        (.node ⟨.one,.one,.w2,.one,.zero,.zero,.one,.w⟩
          (.node ⟨.one,.one,.w2,.zero,.w,.w,.one,.zero⟩
            (.node ⟨.one,.one,.w2,.zero,.one,.one,.w,.zero⟩ (.node ⟨.one,.one,.w2,.zero,.one,.one,.zero,.w2⟩ (.node ⟨.one,.one,.w2,.zero,.one,.zero,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w2,.one,.zero,.zero,.one,.zero⟩ (.node ⟨.one,.one,.w2,.one,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.one,.w2,.zero,.w2,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.one,.zero,.zero,.one,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.w2,.one,.zero,.one,.w2,.w⟩
            (.node ⟨.one,.one,.w2,.one,.zero,.zero,.w2,.zero⟩ (.node ⟨.one,.one,.w2,.one,.zero,.zero,.w,.zero⟩ (.node ⟨.one,.one,.w2,.one,.zero,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.one,.zero,.one,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w2,.one,.one,.zero,.one,.zero⟩ (.node ⟨.one,.one,.w2,.one,.zero,.w2,.one,.zero⟩ (.node ⟨.one,.one,.w2,.one,.zero,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.one,.one,.w2,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.one,.w2,.w2,.zero,.w,.w,.w2⟩
          (.node ⟨.one,.one,.w2,.w,.zero,.zero,.one,.zero⟩
            (.node ⟨.one,.one,.w2,.one,.w2,.zero,.one,.zero⟩ (.node ⟨.one,.one,.w2,.one,.w,.w,.zero,.w⟩ (.node ⟨.one,.one,.w2,.one,.w,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.one,.w2,.zero,.w,.one⟩ .leaf .leaf))
            (.node ⟨.one,.one,.w2,.w,.w2,.w2,.zero,.w2⟩ (.node ⟨.one,.one,.w2,.w,.w,.one,.zero,.w2⟩ (.node ⟨.one,.one,.w2,.w,.one,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.w2,.zero,.zero,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.one,.w2,.w2,.w,.w,.zero,.w2⟩
            (.node ⟨.one,.one,.w2,.w2,.w,.zero,.one,.one⟩ (.node ⟨.one,.one,.w2,.w2,.one,.w2,.w2,.w2⟩ (.node ⟨.one,.one,.w2,.w2,.one,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.one,.w2,.w2,.w,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.w,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.one,.w2,.w2,.w2,.w,.zero,.w⟩ (.node ⟨.one,.one,.w2,.w2,.w2,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.zero,.zero,.zero,.w2,.w2⟩ .leaf .leaf)))))
      (.node ⟨.one,.w,.zero,.w2,.zero,.zero,.w,.zero⟩
        (.node ⟨.one,.w,.zero,.one,.w2,.w,.zero,.w2⟩
          (.node ⟨.one,.w,.zero,.zero,.w2,.one,.w,.w2⟩
            (.node ⟨.one,.w,.zero,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w,.zero,.zero,.w,.w2,.w,.w2⟩ (.node ⟨.one,.w,.zero,.zero,.w,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.zero,.w2,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.zero,.one,.w,.w2,.w,.w⟩ (.node ⟨.one,.w,.zero,.one,.one,.w,.one,.zero⟩ (.node ⟨.one,.w,.zero,.one,.zero,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.one,.w2,.one,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.zero,.w,.w,.one,.w2,.zero⟩
            (.node ⟨.one,.w,.zero,.w,.one,.one,.zero,.w⟩ (.node ⟨.one,.w,.zero,.w,.zero,.w,.w,.zero⟩ (.node ⟨.one,.w,.zero,.one,.w2,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.w,.w,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.zero,.w,.w2,.w,.w,.one⟩ (.node ⟨.one,.w,.zero,.w,.w2,.zero,.one,.one⟩ (.node ⟨.one,.w,.zero,.w,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.w,.w2,.w,.w2,.w⟩ .leaf .leaf))))
        (.node ⟨.one,.w,.one,.zero,.zero,.one,.zero,.w⟩
          (.node ⟨.one,.w,.zero,.w2,.w,.w2,.one,.zero⟩
            (.node ⟨.one,.w,.zero,.w2,.w,.w,.w,.one⟩ (.node ⟨.one,.w,.zero,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w,.zero,.w2,.zero,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.zero,.w2,.w,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.one,.w,.zero,.w2,.w2,.w2,.w2,.zero⟩ (.node ⟨.one,.w,.zero,.w2,.w2,.one,.w,.one⟩ (.node ⟨.one,.w,.zero,.w2,.w2,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.one,.zero,.w,.zero,.zero,.w2⟩
            (.node ⟨.one,.w,.one,.zero,.zero,.w2,.w2,.w2⟩ (.node ⟨.one,.w,.one,.zero,.zero,.w2,.one,.w⟩ (.node ⟨.one,.w,.one,.zero,.zero,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.zero,.one,.zero,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w,.one,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.one,.w,.one,.zero,.w,.one,.zero,.one⟩ (.node ⟨.one,.w,.one,.zero,.w,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.zero,.w2,.zero,.zero,.one⟩ .leaf .leaf))))))
    (.node ⟨.one,.w,.w,.one,.w2,.w,.w,.one⟩
      (.node ⟨.one,.w,.one,.w,.w,.w2,.one,.w⟩
        (.node ⟨.one,.w,.one,.one,.one,.one,.zero,.one⟩
          (.node ⟨.one,.w,.one,.zero,.w2,.one,.zero,.w2⟩
            (.node ⟨.one,.w,.one,.zero,.w2,.zero,.w,.w2⟩ (.node ⟨.one,.w,.one,.zero,.w2,.zero,.one,.w2⟩ (.node ⟨.one,.w,.one,.zero,.w2,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.zero,.w2,.zero,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w,.one,.zero,.w2,.w2,.zero,.w2⟩ (.node ⟨.one,.w,.one,.zero,.w2,.w,.w,.w⟩ (.node ⟨.one,.w,.one,.zero,.w2,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.one,.zero,.one,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.one,.w,.zero,.zero,.w,.zero⟩
            (.node ⟨.one,.w,.one,.one,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w,.one,.one,.w,.one,.w,.w⟩ (.node ⟨.one,.w,.one,.one,.one,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.one,.w2,.one,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.w,.one,.w,.one,.w,.w2,.w⟩ (.node ⟨.one,.w,.one,.w,.one,.w,.one,.zero⟩ (.node ⟨.one,.w,.one,.w,.one,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.w,.w,.zero,.w2,.w2⟩ .leaf .leaf))))
        (.node ⟨.one,.w,.w,.zero,.one,.w,.w,.w⟩
          (.node ⟨.one,.w,.one,.w2,.zero,.w2,.w2,.one⟩
            (.node ⟨.one,.w,.one,.w,.w2,.w,.w,.one⟩ (.node ⟨.one,.w,.one,.w,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w,.one,.w,.w,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.one,.w2,.zero,.w,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w,.zero,.zero,.one,.w,.one⟩ (.node ⟨.one,.w,.one,.w2,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w,.one,.w2,.w,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.zero,.zero,.w,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.w,.one,.one,.one,.w,.w2⟩
            (.node ⟨.one,.w,.w,.zero,.w2,.w,.w,.one⟩ (.node ⟨.one,.w,.w,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w,.w,.zero,.one,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.one,.zero,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w,.one,.w,.w2,.one,.one⟩ (.node ⟨.one,.w,.w,.one,.w,.w,.zero,.zero⟩ (.node ⟨.one,.w,.w,.one,.w,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.one,.w2,.one,.zero,.w⟩ .leaf .leaf)))))
      (.node ⟨.one,.w,.w,.w2,.zero,.w,.zero,.one⟩
        (.node ⟨.one,.w,.w,.w,.w2,.one,.w,.one⟩
          (.node ⟨.one,.w,.w,.w,.one,.w,.w,.one⟩
            (.node ⟨.one,.w,.w,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.one,.w,.w,.w,.zero,.w,.w,.one⟩ (.node ⟨.one,.w,.w,.w,.zero,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.w,.one,.w,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w,.w,.w,.w,.w,.one⟩ (.node ⟨.one,.w,.w,.w,.w,.one,.w,.w⟩ (.node ⟨.one,.w,.w,.w,.w,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.w,.w2,.zero,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.w,.w,.w2,.w,.w,.w⟩
            (.node ⟨.one,.w,.w,.w,.w2,.w,.w,.zero⟩ (.node ⟨.one,.w,.w,.w,.w2,.w,.one,.one⟩ (.node ⟨.one,.w,.w,.w,.w2,.w,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.w,.w2,.w,.w,.one⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w,.w,.w2,.w2,.w,.one⟩ (.node ⟨.one,.w,.w,.w,.w2,.w,.w2,.one⟩ (.node ⟨.one,.w,.w,.w,.w2,.w,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.w2,.zero,.zero,.w2,.w⟩ .leaf .leaf))))
        (.node ⟨.one,.w,.w2,.one,.zero,.zero,.one,.zero⟩
          (.node ⟨.one,.w,.w,.w2,.w2,.one,.w2,.one⟩
            (.node ⟨.one,.w,.w,.w2,.w,.zero,.w2,.w2⟩ (.node ⟨.one,.w,.w,.w2,.w,.zero,.one,.zero⟩ (.node ⟨.one,.w,.w,.w2,.one,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w,.w2,.w2,.one,.w,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w2,.zero,.w,.w2,.one,.one⟩ (.node ⟨.one,.w,.w2,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.one,.w,.w,.w2,.w2,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w2,.zero,.w2,.zero,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.w,.w2,.one,.w,.w2,.w2,.w2⟩
            (.node ⟨.one,.w,.w2,.one,.one,.w,.w2,.w⟩ (.node ⟨.one,.w,.w2,.one,.zero,.w,.w2,.zero⟩ (.node ⟨.one,.w,.w2,.one,.zero,.w,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w2,.one,.w,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w2,.one,.w2,.one,.w,.one⟩ (.node ⟨.one,.w,.w2,.one,.w2,.one,.one,.w⟩ (.node ⟨.one,.w,.w2,.one,.w2,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w2,.one,.w2,.w2,.zero,.w⟩ .leaf .leaf)))))))

private def wt2TreeLRRR : Tree :=
  (.node ⟨.one,.w2,.zero,.w2,.w2,.w2,.w2,.w⟩
    (.node ⟨.one,.w2,.zero,.w,.zero,.w2,.w2,.w2⟩
      (.node ⟨.one,.w2,.zero,.one,.one,.w,.w2,.w2⟩
        (.node ⟨.one,.w2,.zero,.zero,.zero,.zero,.zero,.zero⟩
          (.node ⟨.one,.w,.w2,.w,.w2,.w,.w,.one⟩
            (.node ⟨.one,.w,.w2,.w,.w,.w,.one,.w2⟩ (.node ⟨.one,.w,.w2,.w,.w,.w,.zero,.zero⟩ (.node ⟨.one,.w,.w2,.w,.w,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w2,.w,.w,.w,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w,.w2,.w2,.w,.w,.w,.zero⟩ (.node ⟨.one,.w,.w2,.w2,.one,.w,.w,.w2⟩ (.node ⟨.one,.w,.w2,.w2,.zero,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w,.w2,.w2,.w,.w2,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.zero,.zero,.w2,.one,.w,.one⟩
            (.node ⟨.one,.w2,.zero,.zero,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.zero,.zero,.w,.one,.one⟩ (.node ⟨.one,.w2,.zero,.zero,.zero,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.zero,.w,.w2,.w,.one⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.one,.zero,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.zero,.w2,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.zero,.w2,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.one,.one,.one,.w,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.w2,.zero,.one,.w2,.w,.w2,.w⟩
          (.node ⟨.one,.w2,.zero,.one,.w2,.one,.one,.zero⟩
            (.node ⟨.one,.w2,.zero,.one,.w,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.one,.one,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.one,.one,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.one,.w2,.zero,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.one,.w2,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.one,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.one,.w2,.w,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.w2,.one⟩
            (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.w,.w⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.one,.w⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.w,.zero,.one,.zero,.one⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.w2,.w2⟩ (.node ⟨.one,.w2,.zero,.one,.w2,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w,.zero,.w2,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.w2,.w2⟩
        (.node ⟨.one,.w2,.zero,.w2,.one,.zero,.one,.w2⟩
          (.node ⟨.one,.w2,.zero,.w,.w2,.one,.w,.one⟩
            (.node ⟨.one,.w2,.zero,.w,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.w,.one,.w,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.w,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w,.w2,.zero,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.w2,.zero,.w,.w2,.w⟩ (.node ⟨.one,.w2,.zero,.w2,.zero,.one,.w,.one⟩ (.node ⟨.one,.w2,.zero,.w,.w2,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.zero,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.one,.zero⟩
            (.node ⟨.one,.w2,.zero,.w2,.one,.w,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.one,.one,.w,.one⟩ (.node ⟨.one,.w2,.zero,.w2,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.one,.w⟩ (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.one,.w2,.w,.w2⟩ .leaf .leaf))))
        (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.zero,.one⟩
          (.node ⟨.one,.w2,.zero,.w2,.w,.one,.w,.one⟩
            (.node ⟨.one,.w2,.zero,.w2,.w,.zero,.w,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.w,.zero,.one,.w⟩ (.node ⟨.one,.w2,.zero,.w2,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.w,.zero,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.w2,.w,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.w,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.w,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.w2,.zero,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.w,.w2⟩
            (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.w,.one⟩ (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.w,.zero⟩ (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.w,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.zero,.w2,.w2,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.zero,.w2,.w2,.w,.w,.one⟩ (.node ⟨.one,.w2,.zero,.w2,.w2,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.zero,.w2,.w2,.w2,.w,.one⟩ .leaf .leaf))))))
    (.node ⟨.one,.w2,.one,.w,.one,.w,.w2,.zero⟩
      (.node ⟨.one,.w2,.one,.one,.w2,.zero,.one,.zero⟩
        (.node ⟨.one,.w2,.one,.zero,.w2,.w2,.w2,.zero⟩
          (.node ⟨.one,.w2,.one,.zero,.w,.zero,.zero,.one⟩
            (.node ⟨.one,.w2,.one,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.one,.zero,.zero,.one,.zero,.zero⟩ (.node ⟨.one,.w2,.one,.zero,.zero,.zero,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.zero,.one,.w,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.one,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.one,.w2,.one,.zero,.w,.w,.one,.zero⟩ (.node ⟨.one,.w2,.one,.zero,.w,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.zero,.w2,.one,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.one,.one,.one,.one,.one,.zero⟩
            (.node ⟨.one,.w2,.one,.one,.zero,.w2,.zero,.w⟩ (.node ⟨.one,.w2,.one,.one,.zero,.one,.w2,.w⟩ (.node ⟨.one,.w2,.one,.one,.zero,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.one,.one,.zero,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.one,.one,.w,.zero,.w,.w2⟩ (.node ⟨.one,.w2,.one,.one,.one,.w2,.w2,.zero⟩ (.node ⟨.one,.w2,.one,.one,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.one,.w,.one,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.w2,.one,.one,.w2,.w2,.w2,.w⟩
          (.node ⟨.one,.w2,.one,.one,.w2,.one,.one,.w2⟩
            (.node ⟨.one,.w2,.one,.one,.w2,.one,.one,.one⟩ (.node ⟨.one,.w2,.one,.one,.w2,.one,.one,.zero⟩ (.node ⟨.one,.w2,.one,.one,.w2,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.one,.w2,.one,.one,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.one,.one,.w2,.w,.one,.zero⟩ (.node ⟨.one,.w2,.one,.one,.w2,.one,.w2,.zero⟩ (.node ⟨.one,.w2,.one,.one,.w2,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.one,.w2,.w2,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.one,.w,.one,.one,.zero,.zero⟩
            (.node ⟨.one,.w2,.one,.w,.one,.zero,.one,.one⟩ (.node ⟨.one,.w2,.one,.w,.zero,.w,.w2,.w⟩ (.node ⟨.one,.w2,.one,.w,.zero,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.w,.one,.zero,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.one,.w,.one,.w,.one,.w⟩ (.node ⟨.one,.w2,.one,.w,.one,.w,.zero,.w⟩ (.node ⟨.one,.w2,.one,.w,.one,.one,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.w,.one,.w,.w,.w⟩ .leaf .leaf)))))
      (.node ⟨.one,.w2,.w,.zero,.zero,.w,.zero,.one⟩
        (.node ⟨.one,.w2,.one,.w2,.one,.zero,.w2,.zero⟩
          (.node ⟨.one,.w2,.one,.w,.w,.w,.one,.one⟩
            (.node ⟨.one,.w2,.one,.w,.one,.w,.w2,.w2⟩ (.node ⟨.one,.w2,.one,.w,.one,.w,.w2,.w⟩ (.node ⟨.one,.w2,.one,.w,.one,.w,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.w,.one,.w2,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.one,.w,.w2,.w,.w2,.w⟩ (.node ⟨.one,.w2,.one,.w,.w2,.one,.one,.zero⟩ (.node ⟨.one,.w2,.one,.w,.w,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.w2,.zero,.w,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.one,.w2,.w2,.one,.w,.one⟩
            (.node ⟨.one,.w2,.one,.w2,.w,.w2,.zero,.one⟩ (.node ⟨.one,.w2,.one,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.one,.w2,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.one,.w2,.w2,.one,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w,.zero,.zero,.one,.w2,.w⟩ (.node ⟨.one,.w2,.w,.zero,.zero,.one,.zero,.w2⟩ (.node ⟨.one,.w2,.w,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.zero,.zero,.w,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.one,.w2,.w,.zero,.w,.w,.zero,.w2⟩
          (.node ⟨.one,.w2,.w,.zero,.zero,.w,.w2,.w2⟩
            (.node ⟨.one,.w2,.w,.zero,.zero,.w,.one,.w2⟩ (.node ⟨.one,.w2,.w,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.w,.zero,.zero,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.zero,.zero,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w,.zero,.one,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.w,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.one,.w2,.w,.zero,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.zero,.w,.zero,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.w,.one,.one,.zero,.zero,.w⟩
            (.node ⟨.one,.w2,.w,.one,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.w2,.w,.zero,.w2,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.w,.zero,.w2,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.one,.zero,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w,.one,.one,.w2,.w2,.one⟩ (.node ⟨.one,.w2,.w,.one,.one,.one,.w,.one⟩ .leaf .leaf) (.node ⟨.one,.w2,.w,.one,.w,.one,.w,.w2⟩ .leaf .leaf)))))))

private def wt2TreeLRR : Tree := .node ⟨.one,.w,.w2,.w,.one,.one,.one,.w2⟩ wt2TreeLRRL wt2TreeLRRR

private def wt2TreeLR : Tree := .node ⟨.one,.one,.w2,.zero,.zero,.w2,.zero,.one⟩ wt2TreeLRL wt2TreeLRR

private def wt2TreeL : Tree := .node ⟨.zero,.w2,.one,.w2,.one,.one,.w2,.one⟩ wt2TreeLL wt2TreeLR

private def wt2TreeRLLL : Tree :=
  (.node ⟨.w,.zero,.zero,.w,.one,.w2,.zero,.zero⟩
    (.node ⟨.one,.w2,.w2,.w2,.one,.w2,.one,.w2⟩
      (.node ⟨.one,.w2,.w2,.zero,.w,.w2,.one,.w2⟩
        (.node ⟨.one,.w2,.w,.w2,.zero,.zero,.w2,.zero⟩
          (.node ⟨.one,.w2,.w,.w,.zero,.w2,.w,.zero⟩
            (.node ⟨.one,.w2,.w,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.w,.one,.w2,.w,.one,.w⟩ (.node ⟨.one,.w2,.w,.one,.w2,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.w,.zero,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w,.w,.w,.zero,.w,.w⟩ (.node ⟨.one,.w2,.w,.w,.one,.w,.w2,.w⟩ (.node ⟨.one,.w2,.w,.w,.one,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.w,.w2,.w,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.w,.w2,.w2,.one,.w,.one⟩
            (.node ⟨.one,.w2,.w,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.one,.w2,.w,.w2,.zero,.w,.zero,.w2⟩ (.node ⟨.one,.w2,.w,.w2,.zero,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w,.w2,.w2,.one,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w2,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.one,.w2,.w2,.zero,.zero,.w2,.w,.w2⟩ (.node ⟨.one,.w2,.w2,.zero,.zero,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.zero,.w,.one,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.one,.w2,.w2,.w,.one,.w,.w2,.w⟩
          (.node ⟨.one,.w2,.w2,.one,.w,.w,.zero,.one⟩
            (.node ⟨.one,.w2,.w2,.one,.one,.zero,.w,.zero⟩ (.node ⟨.one,.w2,.w2,.one,.zero,.zero,.one,.zero⟩ (.node ⟨.one,.w2,.w2,.zero,.w2,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.one,.one,.w,.one,.one⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w2,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.one,.w2,.w2,.one,.w2,.w,.w,.w2⟩ (.node ⟨.one,.w2,.w2,.one,.w2,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.w,.zero,.w,.one,.one⟩ .leaf .leaf)))
          (.node ⟨.one,.w2,.w2,.w,.w2,.one,.zero,.w⟩
            (.node ⟨.one,.w2,.w2,.w,.w,.one,.w2,.zero⟩ (.node ⟨.one,.w2,.w2,.w,.w,.zero,.one,.w⟩ (.node ⟨.one,.w2,.w2,.w,.one,.w2,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.w,.w2,.zero,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.one,.w2,.w2,.w2,.zero,.w2,.w,.one⟩ (.node ⟨.one,.w2,.w2,.w2,.zero,.w,.one,.w2⟩ (.node ⟨.one,.w2,.w2,.w,.w2,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.w2,.one,.one,.one,.w⟩ .leaf .leaf)))))
      (.node ⟨.w,.zero,.zero,.zero,.w,.zero,.zero,.zero⟩
        (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.zero,.w2⟩
          (.node ⟨.one,.w2,.w2,.w2,.w,.w2,.zero,.zero⟩
            (.node ⟨.one,.w2,.w2,.w2,.w,.one,.w,.zero⟩ (.node ⟨.one,.w2,.w2,.w2,.w,.zero,.w2,.w⟩ (.node ⟨.one,.w2,.w2,.w2,.one,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.one,.w2,.w2,.w2,.w,.w,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.zero,.one⟩ (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.one,.w2,.w2,.w2,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.zero,.zero,.zero,.w,.zero,.zero⟩
            (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.w2,.zero⟩ (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.w,.zero⟩ (.node ⟨.w,.zero,.zero,.zero,.zero,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.zero,.zero,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.zero,.zero,.one,.w,.w,.zero⟩ (.node ⟨.w,.zero,.zero,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.zero,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.zero,.one,.w2,.zero,.one⟩ .leaf .leaf))))
        (.node ⟨.w,.zero,.zero,.one,.w,.one,.w,.one⟩
          (.node ⟨.w,.zero,.zero,.one,.zero,.zero,.zero,.zero⟩
            (.node ⟨.w,.zero,.zero,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.zero,.zero,.w,.one,.w2,.w2⟩ (.node ⟨.w,.zero,.zero,.zero,.w,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.zero,.w2,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.zero,.one,.one,.w2,.zero,.one⟩ (.node ⟨.w,.zero,.zero,.one,.one,.w,.w2,.w⟩ (.node ⟨.w,.zero,.zero,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.one,.w,.zero,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.zero,.w,.zero,.w2,.zero,.one⟩
            (.node ⟨.w,.zero,.zero,.w,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.zero,.one,.w2,.w,.zero,.w2⟩ (.node ⟨.w,.zero,.zero,.one,.w,.w2,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.w,.zero,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.zero,.w,.one,.one,.one,.w2⟩ (.node ⟨.w,.zero,.zero,.w,.one,.one,.zero,.one⟩ (.node ⟨.w,.zero,.zero,.w,.one,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.w,.one,.w,.zero,.one⟩ .leaf .leaf))))))
    (.node ⟨.w,.zero,.one,.w2,.one,.w,.w,.w⟩
      (.node ⟨.w,.zero,.one,.zero,.one,.one,.w,.w⟩
        (.node ⟨.w,.zero,.zero,.w2,.zero,.zero,.zero,.zero⟩
          (.node ⟨.w,.zero,.zero,.w,.one,.w2,.w,.one⟩
            (.node ⟨.w,.zero,.zero,.w,.one,.w2,.zero,.w2⟩ (.node ⟨.w,.zero,.zero,.w,.one,.w2,.zero,.w⟩ (.node ⟨.w,.zero,.zero,.w,.one,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.w,.one,.w2,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.zero,.w,.w,.w2,.zero,.one⟩ (.node ⟨.w,.zero,.zero,.w,.w,.one,.zero,.zero⟩ (.node ⟨.w,.zero,.zero,.w,.one,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.w,.w2,.w2,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.zero,.w2,.w,.one,.zero,.w⟩
            (.node ⟨.w,.zero,.zero,.w2,.one,.zero,.w2,.w2⟩ (.node ⟨.w,.zero,.zero,.w2,.zero,.w,.w2,.w2⟩ (.node ⟨.w,.zero,.zero,.w2,.zero,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.zero,.w2,.one,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.one,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.zero,.w2,.w,.w,.w,.w2⟩ (.node ⟨.w,.zero,.zero,.w2,.w,.w,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.one,.zero,.zero,.w,.w,.one⟩ .leaf .leaf))))
        (.node ⟨.w,.zero,.one,.w,.zero,.w,.w2,.one⟩
          (.node ⟨.w,.zero,.one,.one,.zero,.w,.one,.zero⟩
            (.node ⟨.w,.zero,.one,.zero,.w2,.zero,.w,.one⟩ (.node ⟨.w,.zero,.one,.zero,.w2,.zero,.one,.w2⟩ (.node ⟨.w,.zero,.one,.zero,.w,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.one,.one,.zero,.one,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.one,.w,.zero,.zero,.w,.zero⟩ (.node ⟨.w,.zero,.one,.one,.one,.one,.one,.one⟩ (.node ⟨.w,.zero,.one,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.one,.w,.zero,.w,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.one,.w,.w2,.one,.zero,.one⟩
            (.node ⟨.w,.zero,.one,.w,.one,.w2,.w,.w2⟩ (.node ⟨.w,.zero,.one,.w,.one,.w2,.one,.zero⟩ (.node ⟨.w,.zero,.one,.w,.one,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.one,.w,.w,.zero,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.one,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.w,.zero,.one,.w2,.zero,.one,.w2,.zero⟩ (.node ⟨.w,.zero,.one,.w2,.zero,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.one,.w2,.zero,.w2,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w,.zero,.w,.one,.zero,.w2,.w2,.w2⟩
        (.node ⟨.w,.zero,.w,.one,.zero,.zero,.zero,.w2⟩
          (.node ⟨.w,.zero,.w,.zero,.one,.one,.w2,.w⟩
            (.node ⟨.w,.zero,.w,.zero,.zero,.w2,.zero,.w2⟩ (.node ⟨.w,.zero,.w,.zero,.zero,.zero,.one,.w2⟩ (.node ⟨.w,.zero,.w,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.zero,.one,.zero,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w,.zero,.w,.one,.zero,.w2⟩ (.node ⟨.w,.zero,.w,.zero,.one,.w2,.w,.w2⟩ (.node ⟨.w,.zero,.w,.zero,.one,.w2,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.zero,.w2,.one,.one,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.w,.one,.zero,.w2,.zero,.one⟩
            (.node ⟨.w,.zero,.w,.one,.zero,.w,.zero,.w2⟩ (.node ⟨.w,.zero,.w,.one,.zero,.one,.w,.w⟩ (.node ⟨.w,.zero,.w,.one,.zero,.one,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.one,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w,.one,.zero,.w2,.one,.w2⟩ (.node ⟨.w,.zero,.w,.one,.zero,.w2,.zero,.w2⟩ (.node ⟨.w,.zero,.w,.one,.zero,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.one,.zero,.w2,.w,.w2⟩ .leaf .leaf))))
        (.node ⟨.w,.zero,.w,.w,.zero,.w,.one,.w2⟩
          (.node ⟨.w,.zero,.w,.one,.w,.one,.one,.w⟩
            (.node ⟨.w,.zero,.w,.one,.one,.w,.zero,.one⟩ (.node ⟨.w,.zero,.w,.one,.one,.one,.one,.w2⟩ (.node ⟨.w,.zero,.w,.one,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.one,.one,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w,.one,.w,.w2,.zero,.w2⟩ (.node ⟨.w,.zero,.w,.one,.w,.w,.w,.w⟩ (.node ⟨.w,.zero,.w,.one,.w,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.one,.w2,.w2,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.w,.w,.one,.w,.w,.zero⟩
            (.node ⟨.w,.zero,.w,.w,.one,.zero,.one,.w⟩ (.node ⟨.w,.zero,.w,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.w,.zero,.w,.w,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.w,.one,.one,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w,.w,.w2,.w,.w2,.one⟩ (.node ⟨.w,.zero,.w,.w,.w,.w,.w2,.w2⟩ (.node ⟨.w,.zero,.w,.w,.one,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.w,.w2,.w2,.zero,.w⟩ .leaf .leaf)))))))

private def wt2TreeRLLR : Tree :=
  (.node ⟨.w,.one,.zero,.one,.w2,.zero,.w2,.one⟩
    (.node ⟨.w,.zero,.w2,.w2,.w,.one,.w2,.zero⟩
      (.node ⟨.w,.zero,.w2,.one,.w2,.zero,.zero,.zero⟩
        (.node ⟨.w,.zero,.w2,.zero,.zero,.w2,.zero,.one⟩
          (.node ⟨.w,.zero,.w,.w2,.w,.w2,.one,.w2⟩
            (.node ⟨.w,.zero,.w,.w2,.one,.w2,.w2,.w2⟩ (.node ⟨.w,.zero,.w,.w2,.one,.w2,.w,.one⟩ (.node ⟨.w,.zero,.w,.w2,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w,.w2,.w,.one,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w2,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.w,.w2,.w2,.w,.zero,.w⟩ (.node ⟨.w,.zero,.w,.w2,.w2,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.zero,.zero,.one,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.w2,.zero,.w2,.w2,.w2,.w2⟩
            (.node ⟨.w,.zero,.w2,.zero,.w2,.w,.zero,.zero⟩ (.node ⟨.w,.zero,.w2,.zero,.w2,.one,.w2,.one⟩ (.node ⟨.w,.zero,.w2,.zero,.one,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.zero,.w2,.w,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w2,.one,.zero,.w2,.zero,.w2⟩ (.node ⟨.w,.zero,.w2,.one,.zero,.w,.zero,.zero⟩ (.node ⟨.w,.zero,.w2,.one,.zero,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.one,.one,.w,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.w,.zero⟩
          (.node ⟨.w,.zero,.w2,.w,.w2,.one,.w,.zero⟩
            (.node ⟨.w,.zero,.w2,.w,.one,.w2,.zero,.one⟩ (.node ⟨.w,.zero,.w2,.w,.zero,.one,.w2,.zero⟩ (.node ⟨.w,.zero,.w2,.w,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.w,.w2,.zero,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.zero,.zero⟩ (.node ⟨.w,.zero,.w2,.w2,.zero,.zero,.w2,.zero⟩ (.node ⟨.w,.zero,.w2,.w,.w2,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.zero,.w2,.w2,.zero,.w,.w2,.zero⟩
            (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.w2,.w⟩ (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.w2,.one⟩ (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.w2,.zero,.one,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.zero,.w2,.w2,.one,.w2,.w2,.w⟩ (.node ⟨.w,.zero,.w2,.w2,.one,.one,.w2,.zero⟩ (.node ⟨.w,.zero,.w2,.w2,.zero,.w2,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.zero,.w2,.w2,.w,.zero,.one,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w,.one,.zero,.one,.one,.w,.w,.w⟩
        (.node ⟨.w,.one,.zero,.zero,.w2,.one,.w2,.w⟩
          (.node ⟨.w,.one,.zero,.zero,.zero,.w2,.w,.w⟩
            (.node ⟨.w,.one,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.zero,.w2,.w2,.w2,.w2,.zero,.w⟩ (.node ⟨.w,.zero,.w2,.w2,.w2,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.zero,.zero,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.zero,.one,.w2,.zero,.zero⟩ (.node ⟨.w,.one,.zero,.zero,.one,.w,.w2,.w⟩ (.node ⟨.w,.one,.zero,.zero,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.zero,.w,.one,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.zero,.one,.one,.one,.one,.w2⟩
            (.node ⟨.w,.one,.zero,.one,.zero,.w2,.one,.w2⟩ (.node ⟨.w,.one,.zero,.one,.zero,.w,.w2,.w⟩ (.node ⟨.w,.one,.zero,.one,.zero,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.one,.zero,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.one,.one,.w,.zero,.w⟩ (.node ⟨.w,.one,.zero,.one,.one,.one,.w2,.w⟩ (.node ⟨.w,.one,.zero,.one,.one,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.one,.w,.one,.w⟩ .leaf .leaf))))
        (.node ⟨.w,.one,.zero,.one,.w,.one,.w,.one⟩
          (.node ⟨.w,.one,.zero,.one,.one,.w2,.w2,.w⟩
            (.node ⟨.w,.one,.zero,.one,.one,.w,.w2,.w⟩ (.node ⟨.w,.one,.zero,.one,.one,.w,.w2,.one⟩ (.node ⟨.w,.one,.zero,.one,.one,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.one,.w,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.one,.w,.one,.one,.one⟩ (.node ⟨.w,.one,.zero,.one,.w,.one,.zero,.one⟩ (.node ⟨.w,.one,.zero,.one,.w,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.w,.one,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.zero,.one,.w,.w,.w2,.w⟩
            (.node ⟨.w,.one,.zero,.one,.w,.one,.w2,.one⟩ (.node ⟨.w,.one,.zero,.one,.w,.one,.w,.w2⟩ (.node ⟨.w,.one,.zero,.one,.w,.one,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.w,.w,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.one,.w2,.zero,.one,.w⟩ (.node ⟨.w,.one,.zero,.one,.w2,.zero,.zero,.zero⟩ (.node ⟨.w,.one,.zero,.one,.w,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.w2,.zero,.w,.w2⟩ .leaf .leaf))))))
    (.node ⟨.w,.one,.one,.one,.zero,.one,.w2,.w⟩
      (.node ⟨.w,.one,.zero,.w,.w,.one,.one,.w2⟩
        (.node ⟨.w,.one,.zero,.w,.one,.one,.one,.w⟩
          (.node ⟨.w,.one,.zero,.w,.zero,.one,.one,.w2⟩
            (.node ⟨.w,.one,.zero,.one,.w2,.w,.w2,.w⟩ (.node ⟨.w,.one,.zero,.one,.w2,.w,.one,.one⟩ (.node ⟨.w,.one,.zero,.one,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.w,.one,.one,.one,.zero⟩ (.node ⟨.w,.one,.zero,.w,.one,.one,.zero,.w2⟩ (.node ⟨.w,.one,.zero,.w,.one,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.w,.one,.one,.one,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.zero,.w,.one,.w,.w,.zero⟩
            (.node ⟨.w,.one,.zero,.w,.one,.one,.w2,.w2⟩ (.node ⟨.w,.one,.zero,.w,.one,.one,.w,.w2⟩ (.node ⟨.w,.one,.zero,.w,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.w,.one,.w,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.w,.one,.w2,.one,.w2⟩ (.node ⟨.w,.one,.zero,.w,.one,.w2,.zero,.one⟩ (.node ⟨.w,.one,.zero,.w,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.w,.one,.w2,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.w,.one,.zero,.w2,.one,.w,.w2,.w⟩
          (.node ⟨.w,.one,.zero,.w2,.zero,.one,.zero,.zero⟩
            (.node ⟨.w,.one,.zero,.w,.w,.w2,.one,.one⟩ (.node ⟨.w,.one,.zero,.w,.w,.w,.w2,.zero⟩ (.node ⟨.w,.one,.zero,.w,.w,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.w,.w2,.one,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.one,.zero,.w2,.one,.zero,.w,.one⟩ (.node ⟨.w,.one,.zero,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.w,.one,.zero,.w2,.zero,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.zero,.w2,.one,.one,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.one,.zero,.zero,.w2,.zero,.one⟩
            (.node ⟨.w,.one,.zero,.w2,.w,.w2,.one,.w2⟩ (.node ⟨.w,.one,.zero,.w2,.w,.one,.w,.one⟩ (.node ⟨.w,.one,.zero,.w2,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.zero,.zero,.one,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.one,.zero,.w2,.one,.w,.one⟩ (.node ⟨.w,.one,.one,.zero,.w,.zero,.zero,.zero⟩ (.node ⟨.w,.one,.one,.zero,.one,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.zero,.w2,.w,.zero,.w2⟩ .leaf .leaf)))))
      (.node ⟨.w,.one,.one,.w2,.one,.w,.one,.one⟩
        (.node ⟨.w,.one,.one,.w,.zero,.zero,.w,.zero⟩
          (.node ⟨.w,.one,.one,.one,.w,.w,.w,.w2⟩
            (.node ⟨.w,.one,.one,.one,.w,.one,.one,.w2⟩ (.node ⟨.w,.one,.one,.one,.one,.w,.w2,.w⟩ (.node ⟨.w,.one,.one,.one,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.one,.w,.one,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.one,.one,.w2,.w,.w2,.zero⟩ (.node ⟨.w,.one,.one,.one,.w2,.one,.zero,.zero⟩ (.node ⟨.w,.one,.one,.one,.w2,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.one,.w2,.w2,.w,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.one,.w,.w,.w2,.w,.w⟩
            (.node ⟨.w,.one,.one,.w,.one,.w2,.w2,.one⟩ (.node ⟨.w,.one,.one,.w,.one,.w,.w,.zero⟩ (.node ⟨.w,.one,.one,.w,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.w,.w,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.one,.w2,.one,.zero,.w,.zero⟩ (.node ⟨.w,.one,.one,.w2,.zero,.w2,.w,.w⟩ (.node ⟨.w,.one,.one,.w,.w2,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.w2,.one,.w,.zero,.w2⟩ .leaf .leaf))))
        (.node ⟨.w,.one,.w,.zero,.one,.w,.w,.zero⟩
          (.node ⟨.w,.one,.w,.zero,.zero,.zero,.w2,.one⟩
            (.node ⟨.w,.one,.one,.w2,.w2,.zero,.w,.w2⟩ (.node ⟨.w,.one,.one,.w2,.w,.w2,.one,.w2⟩ (.node ⟨.w,.one,.one,.w2,.w,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.one,.w2,.w2,.w,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.w,.one,.w,.zero,.zero,.w2,.zero,.one⟩ (.node ⟨.w,.one,.w,.zero,.zero,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.zero,.one,.one,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.w,.one,.zero,.w2,.zero,.w2⟩
            (.node ⟨.w,.one,.w,.zero,.w2,.zero,.w2,.zero⟩ (.node ⟨.w,.one,.w,.zero,.w2,.zero,.zero,.w⟩ (.node ⟨.w,.one,.w,.zero,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.zero,.w2,.w2,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.one,.w,.zero,.one,.zero⟩ (.node ⟨.w,.one,.w,.one,.one,.w,.w2,.w⟩ (.node ⟨.w,.one,.w,.one,.one,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.one,.w,.one,.w,.one⟩ .leaf .leaf)))))))

private def wt2TreeRLL : Tree := .node ⟨.w,.zero,.w,.w2,.zero,.one,.w2,.zero⟩ wt2TreeRLLL wt2TreeRLLR

private def wt2TreeRLRL : Tree :=
  (.node ⟨.w,.w,.zero,.zero,.zero,.w,.zero,.w2⟩
    (.node ⟨.w,.one,.w2,.zero,.zero,.zero,.zero,.one⟩
      (.node ⟨.w,.one,.w,.w,.w2,.zero,.w2,.one⟩
        (.node ⟨.w,.one,.w,.w,.one,.w,.w,.zero⟩
          (.node ⟨.w,.one,.w,.w,.one,.zero,.w,.zero⟩
            (.node ⟨.w,.one,.w,.w,.zero,.w,.one,.w2⟩ (.node ⟨.w,.one,.w,.w,.zero,.one,.zero,.w2⟩ (.node ⟨.w,.one,.w,.one,.w2,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w,.zero,.w,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.w,.one,.w,.zero,.zero⟩ (.node ⟨.w,.one,.w,.w,.one,.one,.w,.zero⟩ (.node ⟨.w,.one,.w,.w,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w,.one,.w,.one,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.w,.w,.one,.w2,.w,.zero⟩
            (.node ⟨.w,.one,.w,.w,.one,.w,.w,.w2⟩ (.node ⟨.w,.one,.w,.w,.one,.w,.w,.w⟩ (.node ⟨.w,.one,.w,.w,.one,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w,.one,.w,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.w,.w,.w,.w,.zero⟩ (.node ⟨.w,.one,.w,.w,.w,.one,.one,.zero⟩ (.node ⟨.w,.one,.w,.w,.w,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w,.w,.w2,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.w,.one,.w,.w2,.w,.w,.one,.w2⟩
          (.node ⟨.w,.one,.w,.w2,.one,.w2,.one,.w2⟩
            (.node ⟨.w,.one,.w,.w2,.zero,.w2,.one,.w2⟩ (.node ⟨.w,.one,.w,.w2,.zero,.zero,.w2,.w2⟩ (.node ⟨.w,.one,.w,.w,.w2,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w2,.one,.w,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.w2,.w,.one,.one,.w2⟩ (.node ⟨.w,.one,.w,.w2,.w,.zero,.w,.w⟩ (.node ⟨.w,.one,.w,.w2,.w,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w2,.w,.w,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.w,.w2,.w,.w2,.one,.w2⟩
            (.node ⟨.w,.one,.w,.w2,.w,.w2,.one,.one⟩ (.node ⟨.w,.one,.w,.w2,.w,.w2,.one,.zero⟩ (.node ⟨.w,.one,.w,.w2,.w,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w2,.w,.w2,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w,.w2,.w2,.w2,.one,.w2⟩ (.node ⟨.w,.one,.w,.w2,.w,.w2,.w2,.w2⟩ (.node ⟨.w,.one,.w,.w2,.w,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w,.w2,.w2,.w2,.w,.w⟩ .leaf .leaf)))))
      (.node ⟨.w,.one,.w2,.one,.one,.w,.zero,.one⟩
        (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.w2,.one⟩
          (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.zero,.one⟩
            (.node ⟨.w,.one,.w2,.zero,.zero,.w,.one,.w2⟩ (.node ⟨.w,.one,.w2,.zero,.zero,.w,.zero,.one⟩ (.node ⟨.w,.one,.w2,.zero,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.one,.one⟩ (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.zero,.w2⟩ (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.zero,.zero,.w2,.w,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.w2,.zero,.w2,.zero,.w,.w2⟩
            (.node ⟨.w,.one,.w2,.zero,.w,.zero,.zero,.w⟩ (.node ⟨.w,.one,.w2,.zero,.one,.w2,.zero,.one⟩ (.node ⟨.w,.one,.w2,.zero,.one,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.zero,.w,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w2,.one,.zero,.w,.w2,.zero⟩ (.node ⟨.w,.one,.w2,.one,.zero,.zero,.one,.zero⟩ (.node ⟨.w,.one,.w2,.zero,.w2,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.one,.zero,.w2,.zero,.one⟩ .leaf .leaf))))
        (.node ⟨.w,.one,.w2,.w,.w,.one,.one,.w⟩
          (.node ⟨.w,.one,.w2,.w,.one,.zero,.zero,.w⟩
            (.node ⟨.w,.one,.w2,.w,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.one,.w2,.one,.w,.one,.w,.one⟩ (.node ⟨.w,.one,.w2,.one,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.w,.zero,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w2,.w,.one,.w2,.w,.w2⟩ (.node ⟨.w,.one,.w2,.w,.one,.w,.w,.zero⟩ (.node ⟨.w,.one,.w2,.w,.one,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.w,.w,.zero,.zero,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.one,.w2,.w2,.one,.w2,.w2,.w⟩
            (.node ⟨.w,.one,.w2,.w2,.zero,.one,.w2,.zero⟩ (.node ⟨.w,.one,.w2,.w,.w2,.w,.w2,.one⟩ (.node ⟨.w,.one,.w2,.w,.w,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.one,.w2,.w2,.zero,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.one,.w2,.w2,.w2,.zero,.w2,.w2⟩ (.node ⟨.w,.one,.w2,.w2,.w,.w2,.one,.w2⟩ (.node ⟨.w,.one,.w2,.w2,.w,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf))))))
    (.node ⟨.w,.w,.one,.one,.w2,.zero,.w,.w⟩
      (.node ⟨.w,.w,.zero,.w2,.zero,.zero,.w2,.one⟩
        (.node ⟨.w,.w,.zero,.w,.zero,.w2,.w,.w⟩
          (.node ⟨.w,.w,.zero,.one,.w,.one,.w,.one⟩
            (.node ⟨.w,.w,.zero,.zero,.w,.w2,.w2,.w2⟩ (.node ⟨.w,.w,.zero,.zero,.w,.w2,.w,.one⟩ (.node ⟨.w,.w,.zero,.zero,.one,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.one,.one,.w,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w,.w,.zero,.w,.zero,.zero,.w,.zero⟩ (.node ⟨.w,.w,.zero,.one,.w2,.w2,.one,.zero⟩ (.node ⟨.w,.w,.zero,.one,.w2,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.w,.zero,.w,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.zero,.w,.one,.w2,.zero,.one⟩
            (.node ⟨.w,.w,.zero,.w,.one,.one,.zero,.w⟩ (.node ⟨.w,.w,.zero,.w,.one,.zero,.w,.w⟩ (.node ⟨.w,.w,.zero,.w,.zero,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.w,.one,.one,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w,.zero,.w,.w2,.w,.w2,.w⟩ (.node ⟨.w,.w,.zero,.w,.w2,.zero,.w2,.one⟩ (.node ⟨.w,.w,.zero,.w,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.w,.w2,.w2,.one,.one⟩ .leaf .leaf))))
        (.node ⟨.w,.w,.one,.zero,.w,.w,.zero,.one⟩
          (.node ⟨.w,.w,.zero,.w2,.w2,.w2,.w,.one⟩
            (.node ⟨.w,.w,.zero,.w2,.one,.one,.one,.zero⟩ (.node ⟨.w,.w,.zero,.w2,.one,.zero,.zero,.zero⟩ (.node ⟨.w,.w,.zero,.w2,.zero,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.zero,.w2,.w,.w,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w,.one,.zero,.one,.w,.w,.one⟩ (.node ⟨.w,.w,.one,.zero,.zero,.one,.zero,.w⟩ (.node ⟨.w,.w,.one,.zero,.zero,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.zero,.w,.zero,.w,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.one,.one,.zero,.w2,.w2,.one⟩
            (.node ⟨.w,.w,.one,.zero,.w2,.w2,.w,.zero⟩ (.node ⟨.w,.w,.one,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.w,.w,.one,.zero,.w,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.one,.zero,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w,.one,.one,.w,.zero,.one,.zero⟩ (.node ⟨.w,.w,.one,.one,.one,.w2,.zero,.w2⟩ (.node ⟨.w,.w,.one,.one,.one,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.one,.w,.one,.one,.one⟩ .leaf .leaf)))))
      (.node ⟨.w,.w,.one,.w,.w2,.w2,.zero,.w2⟩
        (.node ⟨.w,.w,.one,.w,.zero,.one,.w,.zero⟩
          (.node ⟨.w,.w,.one,.w,.zero,.zero,.w,.zero⟩
            (.node ⟨.w,.w,.one,.w,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.w,.one,.one,.w2,.w2,.zero,.one⟩ (.node ⟨.w,.w,.one,.one,.w2,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.w,.zero,.zero,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w,.one,.w,.zero,.zero,.w,.w2⟩ (.node ⟨.w,.w,.one,.w,.zero,.zero,.w,.w⟩ (.node ⟨.w,.w,.one,.w,.zero,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.w,.zero,.zero,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.one,.w,.one,.zero,.w2,.w⟩
            (.node ⟨.w,.w,.one,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.w,.w,.one,.w,.zero,.w,.w,.zero⟩ (.node ⟨.w,.w,.one,.w,.zero,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.w,.one,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w,.one,.w,.w2,.zero,.w,.zero⟩ (.node ⟨.w,.w,.one,.w,.w,.one,.zero,.zero⟩ (.node ⟨.w,.w,.one,.w,.w,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.w,.w2,.w,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.w,.w,.w,.zero,.w,.one,.one,.one⟩
          (.node ⟨.w,.w,.w,.zero,.zero,.one,.one,.zero⟩
            (.node ⟨.w,.w,.one,.w2,.w,.zero,.one,.w⟩ (.node ⟨.w,.w,.one,.w2,.one,.one,.zero,.one⟩ (.node ⟨.w,.w,.one,.w2,.zero,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.one,.w2,.w2,.w,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.w,.w,.w,.zero,.zero,.w2,.one,.w⟩ (.node ⟨.w,.w,.w,.zero,.zero,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.zero,.w,.zero,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.w,.one,.one,.one,.one,.w⟩
            (.node ⟨.w,.w,.w,.one,.zero,.w,.one,.w2⟩ (.node ⟨.w,.w,.w,.zero,.w2,.one,.one,.w⟩ (.node ⟨.w,.w,.w,.zero,.w,.one,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w,.one,.w,.one,.zero,.one⟩ (.node ⟨.w,.w,.w,.one,.w,.zero,.w2,.zero⟩ (.node ⟨.w,.w,.w,.one,.one,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.one,.w,.w2,.zero,.zero⟩ .leaf .leaf)))))))

private def wt2TreeRLRR : Tree :=
  (.node ⟨.w,.w2,.zero,.w2,.w2,.one,.w,.one⟩
    (.node ⟨.w,.w,.w2,.w2,.zero,.zero,.w,.one⟩
      (.node ⟨.w,.w,.w,.w2,.zero,.w,.one,.w2⟩
        (.node ⟨.w,.w,.w,.w,.zero,.w,.w2,.w2⟩
          (.node ⟨.w,.w,.w,.w,.zero,.w,.one,.zero⟩
            (.node ⟨.w,.w,.w,.w,.zero,.one,.one,.w2⟩ (.node ⟨.w,.w,.w,.w,.zero,.zero,.w,.zero⟩ (.node ⟨.w,.w,.w,.w,.zero,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.w,.zero,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w,.w,.zero,.w,.one,.w2⟩ (.node ⟨.w,.w,.w,.w,.zero,.w,.one,.w⟩ (.node ⟨.w,.w,.w,.w,.zero,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.w,.zero,.w,.w,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.w,.w,.w2,.one,.zero,.w⟩
            (.node ⟨.w,.w,.w,.w,.one,.w,.w,.zero⟩ (.node ⟨.w,.w,.w,.w,.one,.w,.one,.w2⟩ (.node ⟨.w,.w,.w,.w,.zero,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.w,.w,.w,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w,.w,.w2,.w,.w2,.zero⟩ (.node ⟨.w,.w,.w,.w,.w2,.w,.w,.one⟩ (.node ⟨.w,.w,.w,.w,.w2,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w,.w,.w2,.w2,.w,.w2⟩ .leaf .leaf))))
        (.node ⟨.w,.w,.w2,.one,.w,.w2,.one,.zero⟩
          (.node ⟨.w,.w,.w2,.zero,.zero,.w2,.w,.w⟩
            (.node ⟨.w,.w,.w,.w2,.w2,.w2,.w2,.one⟩ (.node ⟨.w,.w,.w,.w2,.w,.w2,.one,.w2⟩ (.node ⟨.w,.w,.w,.w2,.one,.w,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.zero,.zero,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w2,.one,.one,.zero,.w2,.w⟩ (.node ⟨.w,.w,.w2,.zero,.w,.one,.zero,.w2⟩ (.node ⟨.w,.w,.w2,.zero,.one,.one,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.one,.one,.w2,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.w,.w2,.w,.zero,.w,.w,.w⟩
            (.node ⟨.w,.w,.w2,.w,.zero,.one,.zero,.w⟩ (.node ⟨.w,.w,.w2,.w,.zero,.zero,.w,.zero⟩ (.node ⟨.w,.w,.w2,.one,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.w,.zero,.w,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w2,.w,.w,.zero,.w2,.w2⟩ (.node ⟨.w,.w,.w2,.w,.one,.one,.w2,.w2⟩ (.node ⟨.w,.w,.w2,.w,.zero,.w,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.w,.w2,.zero,.w2,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w,.w2,.zero,.one,.zero,.w2,.one,.zero⟩
        (.node ⟨.w,.w,.w2,.w2,.w2,.w2,.one,.one⟩
          (.node ⟨.w,.w,.w2,.w2,.one,.w2,.w2,.w⟩
            (.node ⟨.w,.w,.w2,.w2,.one,.one,.w,.w2⟩ (.node ⟨.w,.w,.w2,.w2,.zero,.one,.w2,.zero⟩ (.node ⟨.w,.w,.w2,.w2,.zero,.one,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.w2,.one,.one,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w,.w2,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w,.w,.w2,.w2,.w,.w,.w,.w⟩ (.node ⟨.w,.w,.w2,.w2,.w,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w,.w2,.w2,.w2,.zero,.w2,.one⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.zero,.zero,.one,.w,.w2,.one⟩
            (.node ⟨.w,.w2,.zero,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.w,.w2,.zero,.zero,.zero,.zero,.one,.one⟩ (.node ⟨.w,.w2,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.zero,.one,.zero,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.zero,.zero,.w2,.w2,.zero,.zero⟩ (.node ⟨.w,.w2,.zero,.zero,.w2,.w,.one,.one⟩ (.node ⟨.w,.w2,.zero,.zero,.w2,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.one,.zero,.zero,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.w,.w2,.zero,.w,.one,.w,.w2,.zero⟩
          (.node ⟨.w,.w2,.zero,.one,.w2,.one,.zero,.w⟩
            (.node ⟨.w,.w2,.zero,.one,.one,.w,.w2,.w⟩ (.node ⟨.w,.w2,.zero,.one,.one,.one,.one,.zero⟩ (.node ⟨.w,.w2,.zero,.one,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.one,.w,.one,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.zero,.w,.zero,.w2,.w,.w2⟩ (.node ⟨.w,.w2,.zero,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.zero,.one,.w2,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.w,.one,.one,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.zero,.w2,.one,.zero,.w,.w⟩
            (.node ⟨.w,.w2,.zero,.w,.w2,.one,.w2,.w2⟩ (.node ⟨.w,.w2,.zero,.w,.w,.w2,.w,.zero⟩ (.node ⟨.w,.w2,.zero,.w,.one,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.w2,.zero,.w2,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.zero,.w2,.w,.w,.zero,.w2⟩ (.node ⟨.w,.w2,.zero,.w2,.one,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.zero,.w2,.one,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.zero,.w2,.w2,.zero,.w,.w2⟩ .leaf .leaf))))))
    (.node ⟨.w,.w2,.w,.zero,.one,.w2,.w2,.w2⟩
      (.node ⟨.w,.w2,.one,.w2,.w,.w,.w,.one⟩
        (.node ⟨.w,.w2,.one,.w,.zero,.w2,.zero,.w⟩
          (.node ⟨.w,.w2,.one,.one,.zero,.zero,.zero,.one⟩
            (.node ⟨.w,.w2,.one,.zero,.w,.w,.one,.zero⟩ (.node ⟨.w,.w2,.one,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.w,.w2,.zero,.w2,.w2,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.one,.zero,.w2,.one,.w,.w⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.one,.one,.w2,.w2,.w2,.zero⟩ (.node ⟨.w,.w2,.one,.one,.w2,.one,.one,.zero⟩ (.node ⟨.w,.w2,.one,.one,.w,.w2,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.one,.w,.zero,.zero,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.one,.w,.one,.w,.w2,.w⟩
            (.node ⟨.w,.w2,.one,.w,.one,.one,.zero,.w2⟩ (.node ⟨.w,.w2,.one,.w,.one,.zero,.one,.w⟩ (.node ⟨.w,.w2,.one,.w,.zero,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.one,.w,.one,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.one,.w,.w2,.w2,.w2,.one⟩ (.node ⟨.w,.w2,.one,.w,.w2,.one,.one,.one⟩ (.node ⟨.w,.w2,.one,.w,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.one,.w2,.one,.w2,.w2,.w⟩ .leaf .leaf))))
        (.node ⟨.w,.w2,.w,.zero,.one,.zero,.zero,.zero⟩
          (.node ⟨.w,.w2,.w,.zero,.zero,.zero,.zero,.one⟩
            (.node ⟨.w,.w2,.one,.w2,.w2,.w2,.one,.w2⟩ (.node ⟨.w,.w2,.one,.w2,.w2,.w2,.zero,.zero⟩ (.node ⟨.w,.w2,.one,.w2,.w2,.w,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.one,.w2,.w2,.w2,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.w,.w2,.w,.zero,.zero,.one,.w,.w2⟩ (.node ⟨.w,.w2,.w,.zero,.zero,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.zero,.zero,.w2,.w,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.w,.zero,.one,.zero,.w,.one⟩
            (.node ⟨.w,.w2,.w,.zero,.one,.zero,.zero,.w2⟩ (.node ⟨.w,.w2,.w,.zero,.one,.zero,.zero,.w⟩ (.node ⟨.w,.w2,.w,.zero,.one,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.zero,.one,.zero,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w,.zero,.one,.w,.zero,.one⟩ (.node ⟨.w,.w2,.w,.zero,.one,.one,.zero,.one⟩ (.node ⟨.w,.w2,.w,.zero,.one,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.zero,.one,.w2,.zero,.one⟩ .leaf .leaf)))))
      (.node ⟨.w,.w2,.w,.w2,.w,.w2,.w,.zero⟩
        (.node ⟨.w,.w2,.w,.w,.one,.zero,.zero,.one⟩
          (.node ⟨.w,.w2,.w,.one,.zero,.one,.one,.w⟩
            (.node ⟨.w,.w2,.w,.zero,.w2,.zero,.one,.w2⟩ (.node ⟨.w,.w2,.w,.zero,.w2,.zero,.zero,.one⟩ (.node ⟨.w,.w2,.w,.zero,.w,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.zero,.w2,.w,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w,.one,.w2,.w,.one,.one⟩ (.node ⟨.w,.w2,.w,.one,.one,.zero,.zero,.one⟩ (.node ⟨.w,.w2,.w,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.w,.zero,.w,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.w,.w2,.zero,.zero,.w2,.zero⟩
            (.node ⟨.w,.w2,.w,.w,.w,.w,.zero,.w⟩ (.node ⟨.w,.w2,.w,.w,.w,.one,.zero,.zero⟩ (.node ⟨.w,.w2,.w,.w,.one,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.w,.w2,.w,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w,.w2,.w,.w2,.zero,.one⟩ (.node ⟨.w,.w2,.w,.w2,.one,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.w,.w2,.one,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w,.w2,.w,.w2,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.w,.w2,.w2,.one,.zero,.zero,.one,.w2⟩
          (.node ⟨.w,.w2,.w2,.zero,.zero,.w2,.zero,.one⟩
            (.node ⟨.w,.w2,.w,.w2,.w2,.one,.w,.w2⟩ (.node ⟨.w,.w2,.w,.w2,.w2,.one,.one,.w⟩ (.node ⟨.w,.w2,.w,.w2,.w2,.zero,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.zero,.zero,.w,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w2,.zero,.w,.w2,.one,.one⟩ (.node ⟨.w,.w2,.w2,.zero,.one,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.w2,.zero,.one,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.zero,.w,.w2,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.w2,.one,.w,.one,.one,.w2⟩
            (.node ⟨.w,.w2,.w2,.one,.one,.w,.w2,.w2⟩ (.node ⟨.w,.w2,.w2,.one,.one,.w,.one,.w⟩ (.node ⟨.w,.w2,.w2,.one,.zero,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.one,.one,.w2,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w2,.w,.zero,.zero,.w,.w2⟩ (.node ⟨.w,.w2,.w2,.one,.w2,.zero,.w,.zero⟩ (.node ⟨.w,.w2,.w2,.one,.w2,.zero,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.w,.one,.w,.zero,.w2⟩ .leaf .leaf)))))))

private def wt2TreeRLR : Tree := .node ⟨.w,.w,.w,.one,.w2,.zero,.w,.w2⟩ wt2TreeRLRL wt2TreeRLRR

private def wt2TreeRL : Tree := .node ⟨.w,.one,.w,.one,.w,.w2,.one,.w2⟩ wt2TreeRLL wt2TreeRLR

private def wt2TreeRRLL : Tree :=
  (.node ⟨.w2,.zero,.one,.zero,.one,.w2,.w,.w⟩
    (.node ⟨.w2,.zero,.zero,.zero,.w2,.w,.one,.one⟩
      (.node ⟨.w,.w2,.w2,.w2,.w2,.w,.w,.w⟩
        (.node ⟨.w,.w2,.w2,.w2,.one,.w,.w2,.w⟩
          (.node ⟨.w,.w2,.w2,.w2,.zero,.one,.w2,.zero⟩
            (.node ⟨.w,.w2,.w2,.w,.w2,.one,.w,.w⟩ (.node ⟨.w,.w2,.w2,.w,.w2,.zero,.one,.zero⟩ (.node ⟨.w,.w2,.w2,.w,.w,.w,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.w,.w2,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w2,.w2,.one,.zero,.w2,.w⟩ (.node ⟨.w,.w2,.w2,.w2,.zero,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.w2,.w2,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.w2,.one,.one,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.w2,.one⟩
            (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.w,.w⟩ (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.one,.w⟩ (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w,.w2,.w2,.w2,.w,.w2,.zero,.w2⟩ (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.w2,.w2⟩ (.node ⟨.w,.w2,.w2,.w2,.one,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w,.w2,.w2,.w2,.w,.w2,.w2,.w⟩ .leaf .leaf))))
        (.node ⟨.w2,.zero,.zero,.zero,.zero,.one,.zero,.zero⟩
          (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.zero,.w⟩
            (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w,.w2,.w2,.w2,.w2,.w2,.w2,.w⟩ (.node ⟨.w,.w2,.w2,.w2,.w2,.w,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.w,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.one,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.zero,.zero,.w,.zero,.zero,.zero⟩
            (.node ⟨.w2,.zero,.zero,.zero,.one,.zero,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.zero,.w2,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.zero,.w,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.zero,.one,.w,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.zero,.zero,.w2,.zero,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.zero,.zero,.zero,.w,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.zero,.w2,.zero,.w2,.w⟩ .leaf .leaf)))))
      (.node ⟨.w2,.zero,.zero,.w2,.one,.one,.zero,.w⟩
        (.node ⟨.w2,.zero,.zero,.w,.zero,.one,.zero,.one⟩
          (.node ⟨.w2,.zero,.zero,.one,.w,.one,.zero,.w⟩
            (.node ⟨.w2,.zero,.zero,.one,.zero,.w2,.one,.one⟩ (.node ⟨.w2,.zero,.zero,.one,.zero,.w,.one,.zero⟩ (.node ⟨.w2,.zero,.zero,.one,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.one,.w,.zero,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.zero,.one,.w2,.w2,.w2,.one⟩ (.node ⟨.w2,.zero,.zero,.one,.w2,.w2,.w,.w2⟩ (.node ⟨.w2,.zero,.zero,.one,.w2,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.w,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.zero,.w,.w2,.one,.w2,.w2⟩
            (.node ⟨.w2,.zero,.zero,.w,.w,.w2,.one,.w2⟩ (.node ⟨.w2,.zero,.zero,.w,.w,.one,.zero,.w⟩ (.node ⟨.w2,.zero,.zero,.w,.one,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.w,.w2,.zero,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.zero,.w2,.zero,.zero,.w,.w2⟩ (.node ⟨.w2,.zero,.zero,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.w,.w2,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.w2,.zero,.one,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.w2,.zero,.zero,.w2,.w,.w,.w,.one⟩
          (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.zero,.w2⟩
            (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.zero,.one⟩ (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.w2,.w,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.w2,.w⟩ (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.w,.w⟩ (.node ⟨.w2,.zero,.zero,.w2,.w,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.zero,.w2,.w,.w,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.one,.zero,.zero,.one,.zero,.w⟩
            (.node ⟨.w2,.zero,.zero,.w2,.w2,.w,.zero,.zero⟩ (.node ⟨.w2,.zero,.zero,.w2,.w2,.one,.zero,.w⟩ (.node ⟨.w2,.zero,.zero,.w2,.w,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.one,.zero,.one,.w,.one,.w⟩ (.node ⟨.w2,.zero,.one,.zero,.one,.one,.one,.one⟩ (.node ⟨.w2,.zero,.one,.zero,.zero,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.zero,.one,.w2,.zero,.zero⟩ .leaf .leaf))))))
    (.node ⟨.w2,.zero,.w,.w,.zero,.one,.zero,.one⟩
      (.node ⟨.w2,.zero,.one,.w,.zero,.w2,.zero,.zero⟩
        (.node ⟨.w2,.zero,.one,.one,.zero,.w,.w2,.zero⟩
          (.node ⟨.w2,.zero,.one,.one,.zero,.w,.one,.zero⟩
            (.node ⟨.w2,.zero,.one,.one,.zero,.one,.one,.zero⟩ (.node ⟨.w2,.zero,.one,.one,.zero,.zero,.one,.zero⟩ (.node ⟨.w2,.zero,.one,.zero,.w,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.one,.zero,.w,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.one,.one,.zero,.w,.one,.w2⟩ (.node ⟨.w2,.zero,.one,.one,.zero,.w,.one,.w⟩ (.node ⟨.w2,.zero,.one,.one,.zero,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.one,.zero,.w,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.one,.one,.w,.w,.one,.zero⟩
            (.node ⟨.w2,.zero,.one,.one,.one,.w,.one,.zero⟩ (.node ⟨.w2,.zero,.one,.one,.one,.one,.zero,.w2⟩ (.node ⟨.w2,.zero,.one,.one,.zero,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.one,.w,.one,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.one,.w,.zero,.one,.zero,.one⟩ (.node ⟨.w2,.zero,.one,.one,.w2,.w,.one,.zero⟩ (.node ⟨.w2,.zero,.one,.one,.w2,.zero,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.w,.zero,.w,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.w2,.zero,.w,.zero,.zero,.w2,.w2,.w⟩
          (.node ⟨.w2,.zero,.one,.w2,.one,.zero,.w,.one⟩
            (.node ⟨.w2,.zero,.one,.w2,.zero,.w,.zero,.w⟩ (.node ⟨.w2,.zero,.one,.w,.w,.w2,.zero,.w2⟩ (.node ⟨.w2,.zero,.one,.w,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.one,.w2,.zero,.w,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.one,.w2,.w,.one,.zero,.w⟩ (.node ⟨.w2,.zero,.one,.w2,.one,.w,.w2,.zero⟩ (.node ⟨.w2,.zero,.one,.w2,.one,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.w,.one,.zero,.one,.zero,.zero⟩
            (.node ⟨.w2,.zero,.w,.zero,.w,.w,.w2,.w2⟩ (.node ⟨.w2,.zero,.w,.zero,.one,.zero,.w2,.w⟩ (.node ⟨.w2,.zero,.w,.zero,.one,.zero,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w,.zero,.w2,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w,.one,.zero,.w2,.zero,.w2⟩ (.node ⟨.w2,.zero,.w,.one,.zero,.w,.w2,.w2⟩ (.node ⟨.w2,.zero,.w,.one,.zero,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w,.one,.w,.w2,.w2,.w2⟩ .leaf .leaf)))))
      (.node ⟨.w2,.zero,.w2,.zero,.w2,.w,.zero,.one⟩
        (.node ⟨.w2,.zero,.w,.w2,.w,.one,.w2,.one⟩
          (.node ⟨.w2,.zero,.w,.w2,.zero,.w2,.one,.w⟩
            (.node ⟨.w2,.zero,.w,.w,.w,.w,.w,.w⟩ (.node ⟨.w2,.zero,.w,.w,.zero,.w2,.w,.zero⟩ (.node ⟨.w2,.zero,.w,.w,.zero,.w,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w,.w2,.zero,.zero,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w,.w2,.w,.one,.zero,.w⟩ (.node ⟨.w2,.zero,.w,.w2,.one,.w,.zero,.w⟩ (.node ⟨.w2,.zero,.w,.w2,.zero,.w2,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w,.w2,.w,.one,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.w2,.zero,.one,.w,.w,.w⟩
            (.node ⟨.w2,.zero,.w2,.zero,.zero,.zero,.w,.one⟩ (.node ⟨.w2,.zero,.w2,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w2,.zero,.w,.w2,.w2,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.zero,.zero,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w2,.zero,.w,.one,.w2,.one⟩ (.node ⟨.w2,.zero,.w2,.zero,.w,.one,.w,.w⟩ (.node ⟨.w2,.zero,.w2,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.zero,.w,.w,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.zero,.zero⟩
          (.node ⟨.w2,.zero,.w2,.one,.w,.one,.one,.one⟩
            (.node ⟨.w2,.zero,.w2,.one,.one,.w,.w2,.w2⟩ (.node ⟨.w2,.zero,.w2,.one,.zero,.w,.one,.zero⟩ (.node ⟨.w2,.zero,.w2,.one,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.one,.one,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w2,.one,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.zero,.w2,.one,.w2,.one,.w,.one⟩ (.node ⟨.w2,.zero,.w2,.one,.w,.one,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w,.zero,.zero,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.w,.one⟩
            (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.zero,.w2⟩ (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.zero,.w⟩ (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w2,.w,.zero,.w,.w2,.w2⟩ (.node ⟨.w2,.zero,.w2,.w,.zero,.w,.zero,.one⟩ (.node ⟨.w2,.zero,.w2,.w,.zero,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w,.zero,.w2,.zero,.one⟩ .leaf .leaf)))))))

private def wt2TreeRRLR : Tree :=
  (.node ⟨.w2,.one,.one,.w,.w,.w2,.w,.w2⟩
    (.node ⟨.w2,.one,.zero,.w,.w,.zero,.zero,.zero⟩
      (.node ⟨.w2,.one,.zero,.zero,.zero,.zero,.w,.w⟩
        (.node ⟨.w2,.zero,.w2,.w2,.zero,.one,.w2,.zero⟩
          (.node ⟨.w2,.zero,.w2,.w,.w2,.one,.zero,.one⟩
            (.node ⟨.w2,.zero,.w2,.w,.w,.w,.w,.one⟩ (.node ⟨.w2,.zero,.w2,.w,.w,.one,.zero,.one⟩ (.node ⟨.w2,.zero,.w2,.w,.w,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w,.w,.w2,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w2,.w,.w2,.w2,.w2,.w2⟩ (.node ⟨.w2,.zero,.w2,.w,.w2,.w,.w,.w2⟩ (.node ⟨.w2,.zero,.w2,.w,.w2,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w2,.zero,.one,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.w2,.zero,.w2,.w2,.w,.one,.zero,.w⟩
            (.node ⟨.w2,.zero,.w2,.w2,.one,.w2,.one,.w⟩ (.node ⟨.w2,.zero,.w2,.w2,.one,.one,.zero,.w2⟩ (.node ⟨.w2,.zero,.w2,.w2,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.zero,.w2,.w2,.w,.zero,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.zero,.w2,.w2,.w2,.w2,.one,.one⟩ (.node ⟨.w2,.zero,.w2,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.zero,.w2,.w2,.w,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf))))
        (.node ⟨.w2,.one,.zero,.one,.one,.w2,.w,.zero⟩
          (.node ⟨.w2,.one,.zero,.zero,.w,.zero,.w2,.one⟩
            (.node ⟨.w2,.one,.zero,.zero,.one,.w2,.w,.w⟩ (.node ⟨.w2,.one,.zero,.zero,.one,.w,.one,.w⟩ (.node ⟨.w2,.one,.zero,.zero,.one,.one,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.zero,.one,.one,.zero,.w2,.one⟩ (.node ⟨.w2,.one,.zero,.one,.zero,.one,.one,.zero⟩ (.node ⟨.w2,.one,.zero,.zero,.w,.w2,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.one,.one,.w,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.zero,.w,.zero,.zero,.one,.zero⟩
            (.node ⟨.w2,.one,.zero,.one,.w,.one,.w,.one⟩ (.node ⟨.w2,.one,.zero,.one,.w,.one,.one,.w2⟩ (.node ⟨.w2,.one,.zero,.one,.w,.zero,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.one,.w2,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.zero,.w,.one,.w,.zero,.w2⟩ (.node ⟨.w2,.one,.zero,.w,.one,.one,.one,.w2⟩ (.node ⟨.w2,.one,.zero,.w,.zero,.one,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.w,.one,.w,.w2,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w2,.one,.one,.one,.one,.w2,.one,.one⟩
        (.node ⟨.w2,.one,.one,.zero,.zero,.one,.zero,.w⟩
          (.node ⟨.w2,.one,.zero,.w2,.one,.w,.one,.one⟩
            (.node ⟨.w2,.one,.zero,.w,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.one,.zero,.w,.w,.w2,.one,.w2⟩ (.node ⟨.w2,.one,.zero,.w,.w,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.w2,.zero,.one,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.zero,.w2,.w,.w2,.one,.zero⟩ (.node ⟨.w2,.one,.zero,.w2,.w,.w,.w,.one⟩ (.node ⟨.w2,.one,.zero,.w2,.w,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.zero,.w2,.w2,.one,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.one,.zero,.w2,.one,.w,.w⟩
            (.node ⟨.w2,.one,.one,.zero,.w,.one,.one,.w2⟩ (.node ⟨.w2,.one,.one,.zero,.w,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.one,.zero,.zero,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.zero,.w2,.one,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.one,.one,.zero,.w,.one,.zero⟩ (.node ⟨.w2,.one,.one,.one,.zero,.one,.w2,.w⟩ (.node ⟨.w2,.one,.one,.one,.zero,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.one,.one,.one,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.w2,.one,.one,.one,.w,.w,.one,.w2⟩
          (.node ⟨.w2,.one,.one,.one,.w,.one,.one,.one⟩
            (.node ⟨.w2,.one,.one,.one,.w,.one,.zero,.w2⟩ (.node ⟨.w2,.one,.one,.one,.w,.zero,.one,.w2⟩ (.node ⟨.w2,.one,.one,.one,.one,.w2,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.one,.w,.one,.one,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.one,.one,.w,.one,.w,.w2⟩ (.node ⟨.w2,.one,.one,.one,.w,.one,.one,.w2⟩ (.node ⟨.w2,.one,.one,.one,.w,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.one,.w,.one,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.one,.w,.zero,.one,.zero,.w2⟩
            (.node ⟨.w2,.one,.one,.one,.w2,.one,.one,.w2⟩ (.node ⟨.w2,.one,.one,.one,.w2,.one,.zero,.one⟩ (.node ⟨.w2,.one,.one,.one,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.w,.zero,.zero,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.one,.w,.w,.one,.one,.w2⟩ (.node ⟨.w2,.one,.one,.w,.one,.zero,.w2,.zero⟩ (.node ⟨.w2,.one,.one,.w,.one,.zero,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.w,.w,.w2,.one,.one⟩ .leaf .leaf))))))
    (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.zero,.zero⟩
      (.node ⟨.w2,.one,.w,.w,.one,.w,.w,.zero⟩
        (.node ⟨.w2,.one,.w,.zero,.w,.zero,.zero,.w⟩
          (.node ⟨.w2,.one,.one,.w2,.one,.w,.w2,.w2⟩
            (.node ⟨.w2,.one,.one,.w2,.one,.zero,.w,.zero⟩ (.node ⟨.w2,.one,.one,.w2,.zero,.zero,.w2,.one⟩ (.node ⟨.w2,.one,.one,.w,.w2,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.one,.w2,.one,.one,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.one,.w2,.w2,.w2,.one,.w⟩ (.node ⟨.w2,.one,.one,.w2,.w,.w2,.zero,.one⟩ (.node ⟨.w2,.one,.one,.w2,.w,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w,.zero,.one,.w,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.w,.one,.one,.w2,.w2,.one⟩
            (.node ⟨.w2,.one,.w,.one,.one,.one,.w,.one⟩ (.node ⟨.w2,.one,.w,.one,.one,.one,.zero,.zero⟩ (.node ⟨.w2,.one,.w,.zero,.w2,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w,.one,.one,.one,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w,.w,.zero,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.w,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.w2,.one,.w,.one,.w,.one,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w,.w,.one,.one,.one,.zero⟩ .leaf .leaf))))
        (.node ⟨.w2,.one,.w,.w2,.w,.w2,.w2,.one⟩
          (.node ⟨.w2,.one,.w,.w2,.one,.one,.one,.w⟩
            (.node ⟨.w2,.one,.w,.w2,.zero,.one,.zero,.w2⟩ (.node ⟨.w2,.one,.w,.w2,.zero,.zero,.w2,.zero⟩ (.node ⟨.w2,.one,.w,.w,.w2,.one,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w,.w2,.zero,.one,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w,.w2,.w,.w,.zero,.one⟩ (.node ⟨.w2,.one,.w,.w2,.w,.zero,.w,.w2⟩ (.node ⟨.w2,.one,.w,.w2,.one,.w,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w,.w2,.w,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.w2,.zero,.zero,.w,.w2,.one⟩
            (.node ⟨.w2,.one,.w2,.zero,.zero,.one,.w2,.w2⟩ (.node ⟨.w2,.one,.w2,.zero,.zero,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.w,.w2,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.zero,.zero,.w,.w,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w2,.zero,.one,.zero,.w,.one⟩ (.node ⟨.w2,.one,.w2,.zero,.one,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.w2,.zero,.zero,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.zero,.one,.w2,.zero,.w2⟩ .leaf .leaf)))))
      (.node ⟨.w2,.one,.w2,.one,.w2,.one,.w2,.zero⟩
        (.node ⟨.w2,.one,.w2,.zero,.w,.w2,.zero,.w⟩
          (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.w,.w⟩
            (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.zero,.w2⟩ (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w2,.zero,.w,.one,.one,.one⟩ (.node ⟨.w2,.one,.w2,.zero,.w,.one,.zero,.w⟩ (.node ⟨.w2,.one,.w2,.zero,.w,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.zero,.w,.w,.zero,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.one,.w2,.one,.one,.w,.w2,.one⟩
            (.node ⟨.w2,.one,.w2,.one,.one,.zero,.w,.w⟩ (.node ⟨.w2,.one,.w2,.one,.zero,.zero,.one,.zero⟩ (.node ⟨.w2,.one,.w2,.zero,.w2,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.one,.one,.w,.w,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w2,.one,.w2,.one,.zero,.w⟩ (.node ⟨.w2,.one,.w2,.one,.w,.one,.one,.w2⟩ (.node ⟨.w2,.one,.w2,.one,.w,.zero,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.one,.w2,.one,.w,.one⟩ .leaf .leaf))))
        (.node ⟨.w2,.one,.w2,.w2,.w2,.w2,.zero,.w2⟩
          (.node ⟨.w2,.one,.w2,.w2,.zero,.w2,.w,.one⟩
            (.node ⟨.w2,.one,.w2,.w,.one,.w2,.w,.w⟩ (.node ⟨.w2,.one,.w2,.w,.zero,.w,.w,.w2⟩ (.node ⟨.w2,.one,.w2,.w,.zero,.one,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.w,.w,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.one,.w2,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.one,.w2,.w2,.w,.zero,.zero,.w⟩ (.node ⟨.w2,.one,.w2,.w2,.one,.w2,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.one,.w2,.w2,.w2,.w,.zero,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.zero,.zero,.w,.one,.zero,.zero⟩
            (.node ⟨.w2,.w,.zero,.zero,.zero,.one,.w2,.w2⟩ (.node ⟨.w2,.w,.zero,.zero,.zero,.one,.zero,.w⟩ (.node ⟨.w2,.w,.zero,.zero,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.zero,.one,.w,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.zero,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.zero,.w,.w2,.one,.w2⟩ (.node ⟨.w2,.w,.zero,.zero,.w,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.one,.zero,.w,.zero,.zero⟩ .leaf .leaf)))))))

private def wt2TreeRRL : Tree := .node ⟨.w2,.zero,.w2,.w,.one,.one,.zero,.one⟩ wt2TreeRRLL wt2TreeRRLR

private def wt2TreeRRRL : Tree :=
  (.node ⟨.w2,.w,.one,.one,.zero,.w,.one,.zero⟩
    (.node ⟨.w2,.w,.zero,.w,.w2,.w2,.one,.w2⟩
      (.node ⟨.w2,.w,.zero,.w,.w,.one,.one,.w2⟩
        (.node ⟨.w2,.w,.zero,.w,.zero,.w2,.one,.w2⟩
          (.node ⟨.w2,.w,.zero,.one,.w2,.zero,.zero,.zero⟩
            (.node ⟨.w2,.w,.zero,.one,.w,.w,.w,.one⟩ (.node ⟨.w2,.w,.zero,.one,.w,.zero,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.one,.zero,.w2,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.one,.w,.w2,.one,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w,.zero,.one,.w,.one⟩ (.node ⟨.w2,.w,.zero,.one,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.one,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.zero,.w,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.zero,.w,.one,.one,.zero,.w⟩
            (.node ⟨.w2,.w,.zero,.w,.one,.zero,.w,.w2⟩ (.node ⟨.w2,.w,.zero,.w,.one,.zero,.one,.w⟩ (.node ⟨.w2,.w,.zero,.w,.one,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.one,.zero,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w,.one,.w2,.w,.w⟩ (.node ⟨.w2,.w,.zero,.w,.one,.w2,.one,.w2⟩ (.node ⟨.w2,.w,.zero,.w,.one,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.w,.zero,.one,.w2⟩ .leaf .leaf))))
        (.node ⟨.w2,.w,.zero,.w,.w,.w2,.w2,.w2⟩
          (.node ⟨.w2,.w,.zero,.w,.w,.w2,.one,.zero⟩
            (.node ⟨.w2,.w,.zero,.w,.w,.w,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.w,.w,.w,.w,.one⟩ (.node ⟨.w2,.w,.zero,.w,.w,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.w,.w2,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w,.w,.w2,.one,.w2⟩ (.node ⟨.w2,.w,.zero,.w,.w,.w2,.one,.w⟩ (.node ⟨.w2,.w,.zero,.w,.w,.w2,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.w,.w2,.w,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.zero,.w,.w2,.w,.w,.w⟩
            (.node ⟨.w2,.w,.zero,.w,.w2,.w,.zero,.w⟩ (.node ⟨.w2,.w,.zero,.w,.w2,.one,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.w,.w2,.zero,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.w2,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.w,.zero,.w,.w2,.w,.w2,.one⟩ (.node ⟨.w2,.w,.zero,.w,.w2,.w,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w,.w2,.w,.w2,.w2⟩ .leaf .leaf)))))
      (.node ⟨.w2,.w,.zero,.w2,.w2,.w,.w2,.w⟩
        (.node ⟨.w2,.w,.zero,.w2,.w,.w,.w,.zero⟩
          (.node ⟨.w2,.w,.zero,.w2,.w,.one,.zero,.w⟩
            (.node ⟨.w2,.w,.zero,.w2,.one,.w,.w,.one⟩ (.node ⟨.w2,.w,.zero,.w2,.zero,.w,.w,.one⟩ (.node ⟨.w2,.w,.zero,.w,.w2,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w2,.w,.zero,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w2,.w,.w,.zero,.one⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.one,.w,.one⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w2,.w,.w,.one,.one⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.zero,.w2,.w,.w2,.one,.w2⟩
            (.node ⟨.w2,.w,.zero,.w2,.w,.w,.w,.w2⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.w,.w,.w⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w2,.w,.w,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.zero,.w2,.w2,.one,.w,.w⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.w,.zero,.w2,.w,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.zero,.w2,.w2,.w,.w,.one⟩ .leaf .leaf))))
        (.node ⟨.w2,.w,.one,.zero,.zero,.w,.zero,.w⟩
          (.node ⟨.w2,.w,.one,.zero,.zero,.one,.zero,.w⟩
            (.node ⟨.w2,.w,.one,.zero,.zero,.one,.zero,.zero⟩ (.node ⟨.w2,.w,.one,.zero,.zero,.zero,.zero,.w⟩ (.node ⟨.w2,.w,.zero,.w2,.w2,.w2,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.zero,.zero,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.one,.zero,.zero,.one,.w,.w⟩ (.node ⟨.w2,.w,.one,.zero,.zero,.one,.one,.w⟩ (.node ⟨.w2,.w,.one,.zero,.zero,.one,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.zero,.zero,.one,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.one,.zero,.w,.one,.zero,.w⟩
            (.node ⟨.w2,.w,.one,.zero,.one,.zero,.w2,.one⟩ (.node ⟨.w2,.w,.one,.zero,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w,.one,.zero,.zero,.w2,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.zero,.one,.one,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.one,.zero,.w2,.one,.zero,.w⟩ (.node ⟨.w2,.w,.one,.zero,.w2,.zero,.zero,.w2⟩ (.node ⟨.w2,.w,.one,.zero,.w,.w2,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.one,.zero,.one,.zero,.w⟩ .leaf .leaf))))))
    (.node ⟨.w2,.w,.w,.w,.one,.w2,.one,.zero⟩
      (.node ⟨.w2,.w,.one,.w2,.w2,.w2,.one,.w2⟩
        (.node ⟨.w2,.w,.one,.w,.w2,.w,.w2,.w⟩
          (.node ⟨.w2,.w,.one,.w,.zero,.zero,.w,.zero⟩
            (.node ⟨.w2,.w,.one,.one,.w2,.one,.w,.one⟩ (.node ⟨.w2,.w,.one,.one,.w,.one,.one,.w2⟩ (.node ⟨.w2,.w,.one,.one,.one,.zero,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.one,.w2,.w2,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.one,.w,.w,.w2,.zero,.w⟩ (.node ⟨.w2,.w,.one,.w,.zero,.w2,.one,.zero⟩ (.node ⟨.w2,.w,.one,.w,.zero,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.w,.w,.w2,.one,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.one,.w2,.w,.one,.w2,.one⟩
            (.node ⟨.w2,.w,.one,.w2,.one,.w2,.one,.w⟩ (.node ⟨.w2,.w,.one,.w2,.zero,.one,.zero,.w⟩ (.node ⟨.w2,.w,.one,.w2,.zero,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.w2,.w,.zero,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.one,.w2,.w2,.zero,.zero,.one⟩ (.node ⟨.w2,.w,.one,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.w,.one,.w2,.w,.w,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.one,.w2,.w2,.w,.w,.w2⟩ .leaf .leaf))))
        (.node ⟨.w2,.w,.w,.one,.w,.zero,.w2,.zero⟩
          (.node ⟨.w2,.w,.w,.zero,.w,.one,.w,.zero⟩
            (.node ⟨.w2,.w,.w,.zero,.one,.w,.w2,.w⟩ (.node ⟨.w2,.w,.w,.zero,.zero,.w,.one,.w⟩ (.node ⟨.w2,.w,.w,.zero,.zero,.one,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.zero,.one,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w,.one,.one,.zero,.w2,.one⟩ (.node ⟨.w2,.w,.w,.one,.zero,.one,.w2,.w2⟩ (.node ⟨.w2,.w,.w,.zero,.w2,.zero,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.one,.one,.w2,.w,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.w,.w,.zero,.one,.w2,.w⟩
            (.node ⟨.w2,.w,.w,.one,.w2,.one,.w,.one⟩ (.node ⟨.w2,.w,.w,.one,.w,.w2,.w,.w⟩ (.node ⟨.w2,.w,.w,.one,.w,.w2,.zero,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.one,.w2,.w,.one,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w,.w,.one,.one,.w2,.w2⟩ (.node ⟨.w2,.w,.w,.w,.one,.zero,.w,.one⟩ (.node ⟨.w2,.w,.w,.w,.zero,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.w,.one,.w,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w2,.w,.w2,.zero,.w,.w2,.w2,.zero⟩
        (.node ⟨.w2,.w,.w,.w2,.w2,.zero,.one,.zero⟩
          (.node ⟨.w2,.w,.w,.w2,.zero,.zero,.w2,.zero⟩
            (.node ⟨.w2,.w,.w,.w,.w2,.w,.w2,.w⟩ (.node ⟨.w2,.w,.w,.w,.w2,.w,.w,.one⟩ (.node ⟨.w2,.w,.w,.w,.w,.w2,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.w,.w2,.w2,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w,.w2,.w,.w,.w,.one⟩ (.node ⟨.w2,.w,.w,.w2,.w,.one,.one,.w⟩ (.node ⟨.w2,.w,.w,.w2,.one,.one,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w,.w2,.w,.w2,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.w2,.zero,.one,.zero,.zero,.w2⟩
            (.node ⟨.w2,.w,.w2,.zero,.zero,.one,.zero,.w⟩ (.node ⟨.w2,.w,.w2,.zero,.zero,.zero,.one,.w⟩ (.node ⟨.w2,.w,.w,.w2,.w2,.one,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.zero,.zero,.w2,.zero,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w2,.zero,.w,.zero,.zero,.w⟩ (.node ⟨.w2,.w,.w2,.zero,.one,.one,.w2,.zero⟩ (.node ⟨.w2,.w,.w2,.zero,.one,.zero,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.zero,.w,.w,.w,.zero⟩ .leaf .leaf))))
        (.node ⟨.w2,.w,.w2,.one,.w2,.one,.zero,.one⟩
          (.node ⟨.w2,.w,.w2,.one,.one,.one,.w2,.w2⟩
            (.node ⟨.w2,.w,.w2,.one,.zero,.one,.w,.one⟩ (.node ⟨.w2,.w,.w2,.one,.zero,.zero,.one,.one⟩ (.node ⟨.w2,.w,.w2,.zero,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.one,.one,.one,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w2,.one,.w2,.zero,.w,.one⟩ (.node ⟨.w2,.w,.w2,.one,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.w,.w2,.one,.w,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.one,.w2,.zero,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.w2,.one,.w2,.one,.w,.w2⟩
            (.node ⟨.w2,.w,.w2,.one,.w2,.one,.w,.one⟩ (.node ⟨.w2,.w,.w2,.one,.w2,.one,.w,.zero⟩ (.node ⟨.w2,.w,.w2,.one,.w2,.one,.one,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.one,.w2,.one,.w,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w2,.one,.w2,.w2,.zero,.zero⟩ (.node ⟨.w2,.w,.w2,.one,.w2,.w,.w,.one⟩ (.node ⟨.w2,.w,.w2,.one,.w2,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.one,.w2,.w2,.w,.one⟩ .leaf .leaf)))))))

private def wt2TreeRRRR : Tree :=
  (.node ⟨.w2,.w2,.one,.w2,.w2,.zero,.one,.one⟩
    (.node ⟨.w2,.w2,.zero,.w,.w,.w2,.one,.w2⟩
      (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.w2,.one⟩
        (.node ⟨.w2,.w,.w2,.w2,.one,.zero,.one,.w⟩
          (.node ⟨.w2,.w,.w2,.w,.w2,.one,.w,.one⟩
            (.node ⟨.w2,.w,.w2,.w,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.w,.w2,.w,.w,.w2,.one,.w2⟩ (.node ⟨.w2,.w,.w2,.w,.one,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.w,.w2,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w2,.w2,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w,.w2,.w2,.zero,.w,.zero,.one⟩ (.node ⟨.w2,.w,.w2,.w,.w2,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.w2,.zero,.w2,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w,.w2,.w2,.w,.w,.w2,.zero⟩
            (.node ⟨.w2,.w,.w2,.w2,.w,.one,.w2,.zero⟩ (.node ⟨.w2,.w,.w2,.w2,.w,.zero,.w2,.zero⟩ (.node ⟨.w2,.w,.w2,.w2,.one,.w2,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.w2,.w,.w,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.w,.zero⟩ (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.one,.zero⟩ (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.zero,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.w2,.zero⟩ .leaf .leaf))))
        (.node ⟨.w2,.w2,.zero,.zero,.w2,.one,.one,.one⟩
          (.node ⟨.w2,.w,.w2,.w2,.w2,.w,.w,.zero⟩
            (.node ⟨.w2,.w,.w2,.w2,.w2,.zero,.w2,.w⟩ (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.w2,.w2⟩ (.node ⟨.w2,.w,.w2,.w2,.w,.w2,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w,.w2,.w2,.w2,.one,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.zero,.zero,.zero,.w2,.zero,.one⟩ (.node ⟨.w2,.w2,.zero,.zero,.zero,.zero,.zero,.zero⟩ (.node ⟨.w2,.w,.w2,.w2,.w2,.w2,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.zero,.zero,.w,.zero,.zero,.one⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.zero,.one,.w,.zero,.zero,.zero⟩
            (.node ⟨.w2,.w2,.zero,.one,.zero,.one,.zero,.zero⟩ (.node ⟨.w2,.w2,.zero,.one,.zero,.zero,.one,.w⟩ (.node ⟨.w2,.w2,.zero,.zero,.w2,.one,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.zero,.one,.one,.one,.w2,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.zero,.w,.one,.one,.w,.zero⟩ (.node ⟨.w2,.w2,.zero,.one,.w2,.w2,.w2,.w⟩ (.node ⟨.w2,.w2,.zero,.one,.w,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.zero,.w,.one,.w2,.w,.one⟩ .leaf .leaf)))))
      (.node ⟨.w2,.w2,.one,.one,.zero,.w,.one,.zero⟩
        (.node ⟨.w2,.w2,.zero,.w2,.w,.one,.zero,.w⟩
          (.node ⟨.w2,.w2,.zero,.w2,.zero,.w2,.w,.one⟩
            (.node ⟨.w2,.w2,.zero,.w2,.zero,.one,.one,.w⟩ (.node ⟨.w2,.w2,.zero,.w2,.zero,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.zero,.w,.w2,.w,.w2,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.zero,.w2,.zero,.one,.w2,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.zero,.w2,.one,.w2,.one,.w2⟩ (.node ⟨.w2,.w2,.zero,.w2,.one,.one,.w,.w⟩ (.node ⟨.w2,.w2,.zero,.w2,.one,.zero,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.zero,.w2,.w,.zero,.w2,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.one,.zero,.zero,.one,.w2,.w2⟩
            (.node ⟨.w2,.w2,.zero,.w2,.w2,.one,.w,.one⟩ (.node ⟨.w2,.w2,.zero,.w2,.w,.w,.w,.one⟩ (.node ⟨.w2,.w2,.zero,.w2,.w,.w,.zero,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.zero,.zero,.one,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.one,.one,.zero,.zero,.w2,.w⟩ (.node ⟨.w2,.w2,.one,.zero,.w2,.w,.zero,.one⟩ (.node ⟨.w2,.w2,.one,.zero,.w,.w,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.one,.zero,.w,.zero,.one⟩ .leaf .leaf))))
        (.node ⟨.w2,.w2,.one,.w,.w,.zero,.one,.w2⟩
          (.node ⟨.w2,.w2,.one,.one,.w,.w,.w2,.one⟩
            (.node ⟨.w2,.w2,.one,.one,.w,.one,.one,.w2⟩ (.node ⟨.w2,.w2,.one,.one,.one,.one,.w,.w⟩ (.node ⟨.w2,.w2,.one,.one,.one,.zero,.one,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.one,.w,.w,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.one,.one,.w2,.w2,.w2,.w2⟩ (.node ⟨.w2,.w2,.one,.one,.w2,.w,.zero,.w2⟩ (.node ⟨.w2,.w2,.one,.one,.w2,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.w,.one,.w,.w2,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.one,.w2,.zero,.w2,.one,.w⟩
            (.node ⟨.w2,.w2,.one,.w2,.zero,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.one,.w,.w2,.one,.w,.zero⟩ (.node ⟨.w2,.w2,.one,.w,.w,.one,.one,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.w2,.zero,.w,.zero,.w2⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.one,.w2,.one,.zero,.one,.zero⟩ (.node ⟨.w2,.w2,.one,.w2,.zero,.w2,.w2,.w2⟩ (.node ⟨.w2,.w2,.one,.w2,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.one,.w2,.w,.w,.one,.one⟩ .leaf .leaf))))))
    (.node ⟨.w2,.w2,.w2,.zero,.zero,.one,.w,.w2⟩
      (.node ⟨.w2,.w2,.w,.w,.w2,.zero,.w,.zero⟩
        (.node ⟨.w2,.w2,.w,.one,.one,.w2,.zero,.w⟩
          (.node ⟨.w2,.w2,.w,.zero,.w,.w2,.w2,.w⟩
            (.node ⟨.w2,.w2,.w,.zero,.one,.zero,.zero,.one⟩ (.node ⟨.w2,.w2,.w,.zero,.zero,.w,.zero,.w2⟩ (.node ⟨.w2,.w2,.w,.zero,.zero,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.zero,.one,.one,.w2,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w,.zero,.w2,.w2,.one,.zero⟩ (.node ⟨.w2,.w2,.w,.zero,.w2,.w2,.zero,.w⟩ (.node ⟨.w2,.w2,.w,.zero,.w2,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.one,.zero,.zero,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.w,.w,.one,.zero,.one,.zero⟩
            (.node ⟨.w2,.w2,.w,.w,.zero,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.w,.one,.w2,.zero,.w,.w2⟩ (.node ⟨.w2,.w2,.w,.one,.w,.w,.zero,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w,.zero,.one,.one,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w,.w,.w,.one,.zero,.one⟩ (.node ⟨.w2,.w2,.w,.w,.one,.one,.zero,.w⟩ (.node ⟨.w2,.w2,.w,.w,.one,.zero,.w2,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w,.w,.w2,.one,.one⟩ .leaf .leaf))))
        (.node ⟨.w2,.w2,.w,.w2,.zero,.w,.w2,.zero⟩
          (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.w2,.zero⟩
            (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.one,.zero⟩ (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.zero,.zero⟩ (.node ⟨.w2,.w2,.w,.w,.w2,.w,.w,.w⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.w,.zero⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.w2,.w2⟩ (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.w2,.w⟩ (.node ⟨.w2,.w2,.w,.w2,.zero,.zero,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w2,.zero,.one,.w2,.zero⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.w,.w2,.one,.w2,.zero,.zero⟩
            (.node ⟨.w2,.w2,.w,.w2,.one,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.w,.w2,.zero,.w2,.w2,.zero⟩ (.node ⟨.w2,.w2,.w,.w2,.zero,.w2,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w2,.one,.one,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w,.w2,.w2,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.w,.w2,.w,.zero,.w2,.zero⟩ (.node ⟨.w2,.w2,.w,.w2,.w,.zero,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w,.w2,.w2,.w,.zero,.zero⟩ .leaf .leaf)))))
      (.node ⟨.w2,.w2,.w2,.w2,.zero,.zero,.w,.one⟩
        (.node ⟨.w2,.w2,.w2,.one,.w,.w2,.zero,.w⟩
          (.node ⟨.w2,.w2,.w2,.zero,.w2,.zero,.one,.one⟩
            (.node ⟨.w2,.w2,.w2,.zero,.one,.w,.w,.w2⟩ (.node ⟨.w2,.w2,.w2,.zero,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.zero,.zero,.w,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.zero,.w,.zero,.zero,.w⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w2,.one,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.zero,.w2,.w,.w,.w⟩ (.node ⟨.w2,.w2,.w2,.zero,.w2,.w,.one,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.one,.one,.one,.one,.w⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.w2,.w,.w,.one,.w2,.one⟩
            (.node ⟨.w2,.w2,.w2,.w,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.w,.zero,.one,.zero,.one⟩ (.node ⟨.w2,.w2,.w2,.one,.w2,.one,.w,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.w,.one,.zero,.w2,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w2,.w,.w2,.one,.zero,.zero⟩ (.node ⟨.w2,.w2,.w2,.w,.w2,.zero,.one,.zero⟩ (.node ⟨.w2,.w2,.w2,.w,.w,.w,.w,.w2⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.w,.w2,.w,.zero,.w⟩ .leaf .leaf))))
        (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w2,.one⟩
          (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.one,.one⟩
            (.node ⟨.w2,.w2,.w2,.w2,.zero,.w,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.w2,.zero,.one,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.w2,.zero,.zero,.w2,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.zero,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w,.w⟩ (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w,.one⟩ (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w,.zero⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.w2,.zero,.w2,.w,.w2⟩ .leaf .leaf)))
          (.node ⟨.w2,.w2,.w2,.w2,.one,.w2,.w2,.w⟩
            (.node ⟨.w2,.w2,.w2,.w2,.one,.w2,.one,.zero⟩ (.node ⟨.w2,.w2,.w2,.w2,.one,.w,.zero,.w2⟩ (.node ⟨.w2,.w2,.w2,.w2,.one,.one,.w2,.one⟩ .leaf .leaf) .leaf) (.node ⟨.w2,.w2,.w2,.w2,.one,.w2,.w,.one⟩ .leaf .leaf))
            (.node ⟨.w2,.w2,.w2,.w2,.w,.w2,.w2,.zero⟩ (.node ⟨.w2,.w2,.w2,.w2,.w,.w2,.w,.one⟩ .leaf .leaf) (.node ⟨.w2,.w2,.w2,.w2,.w2,.w2,.w,.one⟩ .leaf .leaf)))))))

private def wt2TreeRRR : Tree := .node ⟨.w2,.w,.w2,.w,.zero,.one,.zero,.one⟩ wt2TreeRRRL wt2TreeRRRR

private def wt2TreeRR : Tree := .node ⟨.w2,.w,.zero,.one,.zero,.w,.w,.w⟩ wt2TreeRRL wt2TreeRRR

private def wt2TreeR : Tree := .node ⟨.w,.w2,.w2,.w,.one,.w2,.w2,.w⟩ wt2TreeRL wt2TreeRR

private def wt2Tree : Tree := .node ⟨.one,.w2,.w,.one,.w2,.zero,.zero,.one⟩ wt2TreeL wt2TreeR

/-! ### Part 4: Pure-Kernel `rfl` Verification of Weight `≤ 2` and Canonical Weight `≤ 3` -/

private def allNZ (f : GF4 → Bool) : Bool :=
  f .one && f .w && f .w2

private lemma allNZ_spec {f : GF4 → Bool} (h : allNZ f = true) :
    ∀ x : GF4, x ≠ 0 → f x = true := by
  unfold allNZ at h
  simp only [Bool.and_eq_true] at h
  intro x hx
  cases x with
  | zero => exact absurd rfl hx
  | one => exact h.1.1
  | w => exact h.1.2
  | w2 => exact h.2

private def allRange (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  let rec go (k fuel : ℕ) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 => f k && go (k + 1) fuel'
  go lo (hi - lo)

private lemma allRange_go_spec (f : ℕ → Bool) (lo fuel : ℕ)
    (h : allRange.go f lo fuel = true) :
    ∀ k, lo ≤ k → k < lo + fuel → f k = true := by
  induction fuel generalizing lo with
  | zero => intro k h1 h2; omega
  | succ fuel' ih =>
    unfold allRange.go at h
    simp only [Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hk : k = lo
    · subst hk; exact h.1
    · exact ih (lo + 1) h.2 k (by omega) (by omega)

private lemma allRange_spec {lo hi : ℕ} {f : ℕ → Bool} (h : allRange lo hi f = true) :
    ∀ k, lo ≤ k → k < hi → f k = true := by
  intro k h1 h2
  exact allRange_go_spec f lo (hi - lo) h k h1 (by omega)

private def checkWtLe2 : Bool :=
  wt2Tree.mem Syn.zero &&
  allRange 0 24 (fun c1 =>
    allNZ (fun v1 =>
      let s1 := colSynFast c1 v1
      wt2Tree.mem s1 &&
      allRange (c1 + 1) 24 (fun c2 =>
        allNZ (fun v2 =>
          wt2Tree.mem (s1.add (colSynFast c2 v2))))))

private theorem checkWtLe2_eq_true : checkWtLe2 = true := rfl

private def checkCanonBlockRange (c0 lo hi : ℕ) : Bool :=
  let s0 := colSynFast c0 .one
  allRange lo hi (fun c1 =>
    allNZ (fun v1 =>
      let s1 := s0.add (colSynFast c1 v1)
      (!s1.isZero) &&
      allRange (c1 + 1) 24 (fun c2 =>
        allNZ (fun v2 =>
          !wt2Tree.mem (s1.add (colSynFast c2 v2))))))

private def checkCanonHeads : Bool :=
  (!((colSynFast 0 .one).isZero)) &&
  (!((colSynFast 6 .one).isZero)) &&
  (!((colSynFast 12 .one).isZero)) &&
  (!((colSynFast 18 .one).isZero))

private theorem checkCanonHeads_eq_true : checkCanonHeads = true := rfl
private theorem checkCanon0_a_eq_true : checkCanonBlockRange 0 1 7 = true := rfl
private theorem checkCanon0_b_eq_true : checkCanonBlockRange 0 7 24 = true := rfl
private theorem checkCanon6_eq_true : checkCanonBlockRange 6 7 24 = true := rfl
private theorem checkCanon12_eq_true : checkCanonBlockRange 12 13 24 = true := rfl
private theorem checkCanon18_eq_true : checkCanonBlockRange 18 19 24 = true := rfl

private lemma wt2Tree_mem_zero : wt2Tree.mem 0 = true := by
  have h := checkWtLe2_eq_true
  unfold checkWtLe2 at h
  simp only [Bool.and_eq_true] at h
  exact h.1

private lemma wt2Tree_mem_wt1 (c1 : Fin 24) (v1 : GF4) (hv1 : v1 ≠ 0) :
    wt2Tree.mem (colSyn c1 v1) = true := by
  have h := checkWtLe2_eq_true
  unfold checkWtLe2 at h
  simp only [Bool.and_eq_true] at h
  have hc1 := allRange_spec h.2 c1.val (Nat.zero_le _) c1.isLt
  have hv1' := allNZ_spec hc1 v1 hv1
  simp only [Bool.and_eq_true] at hv1'
  simpa [colSynFast_eq] using hv1'.1

private lemma wt2Tree_mem_wt2 (c1 c2 : Fin 24) (h12 : c1.val < c2.val)
    (v1 v2 : GF4) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) :
    wt2Tree.mem (colSyn c1 v1 + colSyn c2 v2) = true := by
  have h := checkWtLe2_eq_true
  unfold checkWtLe2 at h
  simp only [Bool.and_eq_true] at h
  have hc1 := allRange_spec h.2 c1.val (Nat.zero_le _) c1.isLt
  have hv1' := allNZ_spec hc1 v1 hv1
  simp only [Bool.and_eq_true] at hv1'
  have hc2 := allRange_spec hv1'.2 c2.val (by omega) c2.isLt
  have hv2' := allNZ_spec hc2 v2 hv2
  simpa [colSynFast_eq, HAdd.hAdd, Add.add] using hv2'

private lemma canon1_ne_zero (b : Fin 4) :
    colSyn ⟨b.val * 6, by omega⟩ .one ≠ 0 := by
  have h := checkCanonHeads_eq_true
  unfold checkCanonHeads at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hb : (colSynFast (b.val * 6) .one).isZero = false := by
    fin_cases b
    · exact h.1.1.1
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  have hc0 : colSynFast (b.val * 6) .one = colSyn ⟨b.val * 6, by omega⟩ .one :=
    colSynFast_eq ⟨b.val * 6, by omega⟩ .one
  intro hz
  have hiz : (colSyn ⟨b.val * 6, by omega⟩ .one).isZero = true := (Syn.isZero_iff _).mpr hz
  rw [← hc0] at hiz
  exact Bool.noConfusion (hb.symm.trans hiz)

private lemma checkCanon_at (b : Fin 4) (c1 : Fin 24) (h01 : b.val * 6 < c1.val) :
    allNZ (fun v1 =>
      let s1 := (colSynFast (b.val * 6) .one).add (colSynFast c1.val v1)
      (!s1.isZero) &&
      allRange (c1.val + 1) 24 (fun c2 =>
        allNZ (fun v2 =>
          !wt2Tree.mem (s1.add (colSynFast c2 v2))))) = true := by
  fin_cases b
  · dsimp only at h01 ⊢
    by_cases hc1 : c1.val < 7
    · exact allRange_spec checkCanon0_a_eq_true c1.val (by omega) hc1
    · exact allRange_spec checkCanon0_b_eq_true c1.val (by omega) c1.isLt
  · dsimp only at h01 ⊢
    exact allRange_spec checkCanon6_eq_true c1.val (by omega) c1.isLt
  · dsimp only at h01 ⊢
    exact allRange_spec checkCanon12_eq_true c1.val (by omega) c1.isLt
  · dsimp only at h01 ⊢
    exact allRange_spec checkCanon18_eq_true c1.val (by omega) c1.isLt

private lemma canon2_ne_zero (b : Fin 4) (c1 : Fin 24) (h01 : b.val * 6 < c1.val)
    (v1 : GF4) (hv1 : v1 ≠ 0) :
    colSyn ⟨b.val * 6, by omega⟩ .one + colSyn c1 v1 ≠ 0 := by
  have hc1 := checkCanon_at b c1 h01
  have hv1' := allNZ_spec hc1 v1 hv1
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv1'
  have hc0 : colSynFast (b.val * 6) .one = colSyn ⟨b.val * 6, by omega⟩ .one :=
    colSynFast_eq ⟨b.val * 6, by omega⟩ .one
  intro hz
  have hiz : (colSyn ⟨b.val * 6, by omega⟩ .one + colSyn c1 v1).isZero = true :=
    (Syn.isZero_iff _).mpr hz
  have hiz' : ((colSynFast (b.val * 6) .one).add (colSynFast c1.val v1)).isZero = true := by
    simpa [hc0, colSynFast_eq, HAdd.hAdd, Add.add] using hiz
  exact Bool.noConfusion (hv1'.1.symm.trans hiz')

private lemma wt2Tree_not_mem_canon3 (b : Fin 4) (c1 c2 : Fin 24)
    (h01 : b.val * 6 < c1.val) (h12 : c1.val < c2.val)
    (v1 v2 : GF4) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) :
    wt2Tree.mem ((colSyn ⟨b.val * 6, by omega⟩ .one + colSyn c1 v1) + colSyn c2 v2) = false := by
  have hc1 := checkCanon_at b c1 h01
  have hv1' := allNZ_spec hc1 v1 hv1
  simp only [Bool.and_eq_true] at hv1'
  have hc2 := allRange_spec hv1'.2 c2.val (by omega) c2.isLt
  have hv2' := allNZ_spec hc2 v2 hv2
  simp only [Bool.not_eq_true'] at hv2'
  have hc0 : colSynFast (b.val * 6) .one = colSyn ⟨b.val * 6, by omega⟩ .one :=
    colSynFast_eq ⟨b.val * 6, by omega⟩ .one
  simpa [hc0, colSynFast_eq, HAdd.hAdd, Add.add] using hv2'

/-! ### Part 5: Connecting Finset Cardinality Splits to the BST Certificates -/

private lemma wt2Tree_mem_synOn_le_two (S : Finset (Fin 24)) (v : Fin 24 → GF4)
    (hcard : S.card ≤ 2) (hnz : ∀ j ∈ S, v j ≠ 0) :
    wt2Tree.mem (synOn S v) = true := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simpa [synOn] using wt2Tree_mem_zero
  · rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨c1, rfl⟩
    have hv1 : v c1 ≠ 0 := hnz c1 (Finset.mem_singleton_self c1)
    simpa [synOn] using wt2Tree_mem_wt1 c1 (v c1) hv1
  · rw [Finset.card_eq_two] at h2
    rcases h2 with ⟨x, y, hxy, rfl⟩
    have hx : v x ≠ 0 := hnz x (by simp)
    have hy : v y ≠ 0 := hnz y (by simp)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hsum : synOn {x, y} v = colSyn x (v x) + colSyn y (v y) := by
        unfold synOn
        rw [Finset.sum_pair hxy]
      rw [hsum]
      exact wt2Tree_mem_wt2 x y hlt (v x) (v y) hx hy
    · have hsum : synOn {x, y} v = colSyn y (v y) + colSyn x (v x) := by
        unfold synOn
        rw [Finset.sum_pair hxy, add_comm]
      rw [hsum]
      exact wt2Tree_mem_wt2 y x hgt (v y) (v x) hy hx

private lemma wt2Tree_not_mem_canon3_synOn (b : Fin 4) (S1 : Finset (Fin 24)) (v : Fin 24 → GF4)
    (hcard : S1.card = 2)
    (hgt : ∀ j ∈ S1, b.val * 6 < j.val)
    (hnz : ∀ j ∈ S1, v j ≠ 0)
    (hc0 : v ⟨b.val * 6, by omega⟩ = .one) :
    wt2Tree.mem (synOn (insert ⟨b.val * 6, by omega⟩ S1) v) = false := by
  set c0 : Fin 24 := ⟨b.val * 6, by omega⟩
  have hc0_not_mem : c0 ∉ S1 := by
    intro hmem
    have hlt := hgt c0 hmem
    change b.val * 6 < b.val * 6 at hlt
    omega
  have hsum_ins : synOn (insert c0 S1) v = colSyn c0 .one + synOn S1 v := by
    unfold synOn
    rw [Finset.sum_insert hc0_not_mem, hc0]
  rw [hsum_ins]
  rw [Finset.card_eq_two] at hcard
  rcases hcard with ⟨x, y, hxy, rfl⟩
  have hx_gt : b.val * 6 < x.val := hgt x (by simp)
  have hy_gt : b.val * 6 < y.val := hgt y (by simp)
  have hx : v x ≠ 0 := hnz x (by simp)
  have hy : v y ≠ 0 := hnz y (by simp)
  rcases lt_or_gt_of_ne hxy with hlt | hgt'
  · have hs1 : synOn {x, y} v = colSyn x (v x) + colSyn y (v y) := by
      unfold synOn; rw [Finset.sum_pair hxy]
    rw [hs1, ← add_assoc]
    exact wt2Tree_not_mem_canon3 b x y hx_gt hlt (v x) (v y) hx hy
  · have hs1 : synOn {x, y} v = colSyn y (v y) + colSyn x (v x) := by
      unfold synOn; rw [Finset.sum_pair hxy, add_comm]
    rw [hs1, ← add_assoc]
    exact wt2Tree_not_mem_canon3 b y x hy_gt hgt' (v y) (v x) hy hx

/-! ### Part 6: Dual Minimum Distance `≥ 6`, Logical Distance `≥ 6`, and Combined Certification -/

/-- Theorem 3: Exact dual minimum distance lower bound `d(C^⊥_H) ≥ 6` (also certifying purity). -/
public theorem dual_min_distance_ge_six :
    ∀ v : Fin 24 → GF4, InHermitianDual v → v ≠ 0 → 6 ≤ hammingWeight v := by
  intro v hv hne
  by_contra hlt
  have hle5 : hammingWeight v ≤ 5 := by omega
  -- Step 1: Find the minimum block b : Fin 4 containing a nonzero entry of v.
  have hex : ∃ j : Fin 24, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext j
    exact hall j
  let activeBlocks : Finset (Fin 4) :=
    Finset.univ.filter fun b : Fin 4 => ∃ j : Fin 24, j.val / 6 = b.val ∧ v j ≠ 0
  have hab_ne : activeBlocks.Nonempty := by
    rcases hex with ⟨j, hj⟩
    refine ⟨⟨j.val / 6, by omega⟩, ?_⟩
    simp only [activeBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, rfl, hj⟩
  let b : Fin 4 := activeBlocks.min' hab_ne
  have hb_mem : b ∈ activeBlocks := Finset.min'_mem activeBlocks hab_ne
  simp only [activeBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hb_mem
  rcases hb_mem with ⟨j0, hj0_blk, hj0_nz⟩
  have hlower_zero : ∀ j : Fin 24, j.val < b.val * 6 → v j = 0 := by
    intro j hj
    by_contra hj_nz
    have hbj_mem : (⟨j.val / 6, by omega⟩ : Fin 4) ∈ activeBlocks := by
      simp only [activeBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, rfl, hj_nz⟩
    have hmin : b ≤ ⟨j.val / 6, by omega⟩ := Finset.min'_le activeBlocks _ hbj_mem
    have : b.val ≤ j.val / 6 := hmin
    omega
  -- Step 2: Shift block-cyclically so j0 lands at c0 = b * 6.
  let r : Fin 6 := ⟨(6 - j0.val % 6) % 6, by omega⟩
  let v1 : Fin 24 → GF4 := shiftVec^[r.val] v
  have hv1_dual : InHermitianDual v1 := inHermitianDual_shiftVec_iter r.val hv
  have hv1_wt : hammingWeight v1 ≤ 5 := by
    simpa [v1, hammingWeight_shiftVec_iter] using hle5
  set c0 : Fin 24 := ⟨b.val * 6, by omega⟩
  have hv1_c0 : v1 c0 ≠ 0 := by
    change (shiftVec^[r.val] v) c0 ≠ 0
    rw [shiftVec_iter_eval]
    have hidx : shiftIdxInv^[r.val] c0 = j0 := by
      rw [shiftIdxInv_iter_at_zero b r]
      apply Fin.ext
      dsimp only [r]
      omega
    rw [hidx]
    exact hj0_nz
  have hv1_lower_zero : ∀ j : Fin 24, j.val < b.val * 6 → v1 j = 0 := by
    intro j hj
    change (shiftVec^[r.val] v) j = 0
    rw [shiftVec_iter_eval]
    apply hlower_zero
    have hblk := shiftIdxInv_iter_block r.val j
    omega
  -- Step 3: Scale by (v1 c0)⁻¹ so v2 c0 = 1.
  let α : GF4 := GF4.inv (v1 c0)
  have hα_nz : α ≠ 0 := GF4.inv_ne_zero hv1_c0
  let v2 : Fin 24 → GF4 := scaleVec α v1
  have hv2_dual : InHermitianDual v2 := inHermitianDual_scaleVec α hv1_dual
  have hv2_wt : hammingWeight v2 ≤ 5 := by
    simpa [v2, hammingWeight_scaleVec hα_nz] using hv1_wt
  have hv2_c0 : v2 c0 = .one := GF4.inv_mul_self hv1_c0
  have hv2_lower_zero : ∀ j : Fin 24, j.val < b.val * 6 → v2 j = 0 := by
    intro j hj
    simp only [v2, scaleVec, hv1_lower_zero j hj, GF4.mul_zero]
  -- Step 4: Analyze S = supp(v2) and S' = S.erase c0 (card ≤ 4).
  let S : Finset (Fin 24) := Finset.univ.filter fun j : Fin 24 => v2 j ≠ 0
  have hc0_mem_S : c0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hv2_c0]
    decide
  let S' : Finset (Fin 24) := S.erase c0
  have hS'_card : S'.card ≤ 4 := by
    have hcard_eq : S'.card + 1 = S.card := Finset.card_erase_add_one hc0_mem_S
    have hS_le5 : S.card ≤ 5 := hv2_wt
    omega
  have hc0_not_S' : c0 ∉ S' := Finset.notMem_erase c0 S
  have hsyn_S_zero : synOn S v2 = 0 := by
    have htot := synOn_univ_eq_zero_of_dual hv2_dual
    rw [← htot]
    unfold synOn
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro j _ hj_not
    have hvj : v2 j = 0 := by
      by_contra hnz
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
    rw [hvj, colSyn_zero]
  have hS'_gt : ∀ j ∈ S', b.val * 6 < j.val := by
    intro j hjS'
    have hj_ne : j ≠ c0 := (Finset.mem_erase.mp hjS').1
    have hj_nz : v2 j ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hjS').2).2
    have hge : b.val * 6 ≤ j.val := by
      by_contra hlt'
      exact hj_nz (hv2_lower_zero j (by omega))
    have hne_val : j.val ≠ b.val * 6 := fun heq => hj_ne (Fin.ext heq)
    omega
  have hS'_nz : ∀ j ∈ S', v2 j ≠ 0 := by
    intro j hjS'
    exact (Finset.mem_filter.mp (Finset.erase_subset c0 S hjS')).2
  -- Case split on |S'|: 0 (wt 1), 1 (wt 2), or ≥ 2 (wt 3, 4, 5).
  by_cases hS'_lt2 : S'.card < 2
  · have hS'_01 : S'.card = 0 ∨ S'.card = 1 := by omega
    rcases hS'_01 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      have hS_eq : S = {c0} := by
        rw [← Finset.insert_erase hc0_mem_S]
        change insert c0 S' = {c0}
        rw [h0]
        rfl
      rw [hS_eq] at hsyn_S_zero
      have hsyn1 : synOn {c0} v2 = colSyn c0 .one := by simp [synOn, hv2_c0]
      rw [hsyn1] at hsyn_S_zero
      exact canon1_ne_zero b hsyn_S_zero
    · rw [Finset.card_eq_one] at h1
      rcases h1 with ⟨c1, hc1_eq⟩
      have hc1_mem : c1 ∈ S' := by rw [hc1_eq]; exact Finset.mem_singleton_self c1
      have hS_eq : S = insert c0 {c1} := by
        rw [← Finset.insert_erase hc0_mem_S]
        change insert c0 S' = insert c0 {c1}
        rw [hc1_eq]
      have hc0_ne_c1 : c0 ≠ c1 := fun h => hc0_not_S' (h ▸ hc1_mem)
      rw [hS_eq] at hsyn_S_zero
      have hsyn2 : synOn (insert c0 {c1}) v2 = colSyn c0 .one + colSyn c1 (v2 c1) := by
        unfold synOn
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr hc0_ne_c1), Finset.sum_singleton, hv2_c0]
      rw [hsyn2] at hsyn_S_zero
      exact canon2_ne_zero b c1 (hS'_gt c1 hc1_mem) (v2 c1) (hS'_nz c1 hc1_mem) hsyn_S_zero
  · have hge2 : 2 ≤ S'.card := by omega
    obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq hge2
    let S2 : Finset (Fin 24) := S' \ S1
    have hS2_sub : S2 ⊆ S' := Finset.sdiff_subset
    have hS2_card : S2.card ≤ 2 := by
      have hdiff : S2.card = S'.card - S1.card := by
        change (S' \ S1).card = S'.card - S1.card
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS1_sub]
      omega
    have hc0_not_S2 : c0 ∉ S2 := fun h => hc0_not_S' (hS2_sub h)
    have hdisj_ins : Disjoint (insert c0 S1) S2 :=
      Finset.disjoint_insert_left.mpr ⟨hc0_not_S2, Finset.disjoint_sdiff⟩
    have hunion_S : insert c0 S1 ∪ S2 = S := by
      rw [Finset.insert_union]
      change insert c0 (S1 ∪ (S' \ S1)) = S
      rw [Finset.union_sdiff_of_subset hS1_sub, Finset.insert_erase hc0_mem_S]
    have hsyn_add_zero : synOn (insert c0 S1) v2 + synOn S2 v2 = 0 := by
      unfold synOn
      rw [← Finset.sum_union hdisj_ins, hunion_S]
      exact hsyn_S_zero
    have hsyn_eq : synOn (insert c0 S1) v2 = synOn S2 v2 :=
      (Syn.add_eq_zero_iff _ _).mp hsyn_add_zero
    have hmem_S2 : wt2Tree.mem (synOn S2 v2) = true :=
      wt2Tree_mem_synOn_le_two S2 v2 hS2_card (fun j hj => hS'_nz j (hS2_sub hj))
    have hnot_mem_S1 : wt2Tree.mem (synOn (insert c0 S1) v2) = false :=
      wt2Tree_not_mem_canon3_synOn b S1 v2 hS1_card
        (fun j hj => hS'_gt j (hS1_sub hj))
        (fun j hj => hS'_nz j (hS1_sub hj))
        hv2_c0
    rw [hsyn_eq, hmem_S2] at hnot_mem_S1
    exact Bool.noConfusion hnot_mem_S1

/-- Theorem 4: Exact logical minimum distance lower bound `∀ v ∈ C^⊥_H \ C, wt(v) ≥ 6`. -/
public theorem logical_min_distance_ge_six :
    ∀ v : Fin 24 → GF4, InHermitianDual v → ¬ InStabilizerCode v → 6 ≤ hammingWeight v := by
  intro v hv hnot
  have hne : v ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨fun _ => 0, fun j => ?_⟩
    subst hzero
    simp [GF4.zero_mul]
  exact dual_min_distance_ge_six v hv hne

/-- Theorem 6: Combined certification of the pure `[[24, 8, 6]]_2` quantum stabilizer code. -/
public theorem quantum_code_24_8_6_parameters :
    (∀ i j : Fin 8, hermitianInner (H i) (H j) = 0) ∧
    (∀ c : Fin 8 → GF4, (∀ j : Fin 24, ∑ i : Fin 8, c i * H i j = 0) → ∀ i : Fin 8, c i = 0) ∧
    (∀ v : Fin 24 → GF4, InHermitianDual v → v ≠ 0 → 6 ≤ hammingWeight v) ∧
    (∀ v : Fin 24 → GF4, InHermitianDual v → ¬ InStabilizerCode v → 6 ≤ hammingWeight v) ∧
    (InHermitianDual witness ∧ ¬ InStabilizerCode witness ∧ hammingWeight witness = 6) :=
  ⟨hermitian_self_orthogonal,
   stabilizer_full_rank,
   dual_min_distance_ge_six,
   logical_min_distance_ge_six,
   witness_exact_distance_six⟩

end QEC24_8_6
