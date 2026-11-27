module
public import Mathlib
public import PdtCoxElt
public import PdtCoxeterBridge

@[expose] public section
/-!
# The mirror of the plastic / `E_m` family, and the `D_n` contrast

Mathematics only. `P = X³ − X − 1`, `P* = X³ + X² − 1`.

* `mirror_identity`, `mirror_reverse` — `x³·P(1/x) = −P*(x)`; equivalently
  `reverse P = −P*`.
* `family_antireciprocal`, `family_reflect` — every Bedford–Kim member
  `χ_n = X^(n+1)·P + P*` is anti-reciprocal of degree `n + 4`:
  `x^(n+4)·χ_n(1/x) = −χ_n(x)`, i.e. `reflect (n+4) χ_n = −χ_n`.
* `plastic_not_reciprocal`, `plastic_inv_not_root`,
  `plastic_salem_nondegenerate` — `P` is not `±` its reversal, and no root
  of `P` in any field has its inverse as a root.
* `coxeter_E_antireciprocal` — `(X − 1)·charpoly(c_{E_m})` has degree
  `m + 1` and is anti-reciprocal at that degree, for every `m ≥ 4`
  (from `coxeter_E_bridge` and `family_reflect`).
* `coxeter_D_bridge`, `coxeter_D_unit_circle` — for the `D_n = T(2,2,n−2)`
  star tree, `(X − 1)·charpoly(c_{D_n}) = (X² − 1)(X^(n−1) + 1)`, so every
  eigenvalue of the Coxeter element is on the unit circle.  Here the seed
  `X² − 1` is its own reversal up to sign (`d_seed_reverse`), in contrast to
  `plastic_not_reciprocal`.  The unimodularity is a consequence of `D_n` being
  of finite type (its Coxeter element has finite order `2n − 2`), not of the
  seed's self-reversal: `E_4, …, E_9` have the non-reciprocal seed `P` and
  unimodular spectra.
-/

namespace PlasticThreshold.CoxeterMirror

open Polynomial Matrix

/-! ### The mirror identity -/

/-- `x³·P(1/x) = −P*(x)` over any field, `x ≠ 0`. -/
theorem mirror_identity {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    x ^ 3 * ((x⁻¹) ^ 3 - x⁻¹ - 1) = -(x ^ 3 + x ^ 2 - 1) := by
  field_simp
  ring

/-- The reversal of `X³ − X − 1` is `−(X³ + X² − 1)`, over any nontrivial
commutative ring. -/
theorem mirror_reverse {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 3 - X - 1 : R[X]).reverse = -(X ^ 3 + X ^ 2 - 1) := by
  have hdeg : (X ^ 3 - X - 1 : R[X]).natDegree = 3 := by compute_degree!
  rw [reverse, hdeg, reflect_sub, reflect_sub, reflect_monomial, reflect_one,
    show (X : R[X]) = X ^ 1 from (pow_one X).symm, reflect_monomial]
  rw [revAt_le (by norm_num), revAt_le (by norm_num)]
  norm_num
  ring

/-! ### Anti-reciprocity of the family -/

/-- `x^(n+4)·χ_n(1/x) = −χ_n(x)` over any field, `x ≠ 0`. -/
theorem family_antireciprocal (n : ℕ) {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    x ^ (n + 4) * ((x⁻¹) ^ (n + 1) * ((x⁻¹) ^ 3 - x⁻¹ - 1) + ((x⁻¹) ^ 3 + (x⁻¹) ^ 2 - 1))
      = -(x ^ (n + 1) * (x ^ 3 - x - 1) + (x ^ 3 + x ^ 2 - 1)) := by
  set y := x⁻¹ with hy
  have f : x * y = 1 := mul_inv_cancel₀ hx
  have e : (x * y) ^ (n + 1) = 1 := by rw [f, one_pow]
  linear_combination x ^ 3 * (y ^ 3 - y - 1) * e
    + (x ^ 2 * y ^ 2 + x * y + 1 - x ^ 2) * f
    + x ^ (n + 1) * ((x ^ 2 * y ^ 2 + x * y + 1) + x * (x * y + 1)) * f

/-- `reflect (n+4) χ_n = −χ_n`, over any commutative ring. -/
theorem family_reflect (n : ℕ) {R : Type*} [CommRing R] :
    (X ^ (n + 1) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) : R[X]).reflect (n + 4)
      = -(X ^ (n + 1) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)) := by
  have hexp : (X ^ (n + 1) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1) : R[X])
      = X ^ (n + 4) - X ^ (n + 2) - X ^ (n + 1) + X ^ 3 + X ^ 2 - 1 := by ring
  rw [hexp]
  simp only [reflect_sub, reflect_add, reflect_monomial, reflect_one]
  rw [revAt_le (le_refl _), revAt_le (by omega), revAt_le (by omega), revAt_le (by omega),
    revAt_le (by omega)]
  rw [show n + 4 - (n + 4) = 0 by omega, show n + 4 - (n + 2) = 2 by omega,
    show n + 4 - (n + 1) = 3 by omega, show n + 4 - 3 = n + 1 by omega,
    show n + 4 - 2 = n + 2 by omega]
  ring

/-! ### The plastic polynomial is not its own mirror -/

/-- `X³ − X − 1` is neither its reversal nor the negative of its reversal. -/
theorem plastic_not_reciprocal :
    (X ^ 3 - X - 1 : ℤ[X]) ≠ (X ^ 3 - X - 1 : ℤ[X]).reverse ∧
      (X ^ 3 - X - 1 : ℤ[X]) ≠ -(X ^ 3 - X - 1 : ℤ[X]).reverse := by
  rw [mirror_reverse]
  constructor
  · intro h
    have h2 := congrArg (eval 2) h
    norm_num at h2
  · intro h
    have h2 := congrArg (eval 2) h
    norm_num at h2

/-- In any field, if `ρ³ = ρ + 1` then `ρ⁻¹` is not a root of `X³ − X − 1`:
the roots of `X³ − X − 1` are not closed under inversion. -/
theorem plastic_inv_not_root {K : Type*} [Field K] (rho : K) (hrho : rho ^ 3 = rho + 1) :
    (rho⁻¹) ^ 3 ≠ rho⁻¹ + 1 := by
  intro h
  have h0 : rho ≠ 0 := by
    rintro rfl
    norm_num at hrho
  have h1 : rho * rho⁻¹ = 1 := mul_inv_cancel₀ h0
  -- multiply `h` by `ρ³`: `1 = ρ² + ρ³ = ρ² + ρ + 1`, so `ρ(ρ + 1) = 0`
  have h2 : rho * (rho + 1) = 0 := by
    have : rho ^ 3 * (rho⁻¹) ^ 3 = rho ^ 3 * (rho⁻¹ + 1) := by rw [h]
    have e3 : rho ^ 3 * (rho⁻¹) ^ 3 = 1 := by rw [← mul_pow, h1, one_pow]
    have e1 : rho ^ 3 * rho⁻¹ = rho ^ 2 := by
      rw [pow_succ, mul_assoc, h1, mul_one]
    linear_combination (-1 : K) * this + e3 - e1 - hrho
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact h0 h3
  · have h4 : rho = -1 := by linear_combination h3
    rw [h4] at hrho
    -- `(-1)³ = -1 + 1` gives `-1 = 0`
    have h5 : (1 : K) = 0 := by linear_combination -hrho
    exact one_ne_zero h5

/-- The nondegeneracy hypothesis `P(1/α) ≠ 0` of Salem's mirror construction,
for the plastic polynomial at any real root `ρ` of `x³ = x + 1`. -/
theorem plastic_salem_nondegenerate (rho : ℝ) (hrho : rho ^ 3 = rho + 1) :
    ((X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom ℝ)).eval rho⁻¹ ≠ 0 := by
  have h := plastic_inv_not_root rho hrho
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    eval_sub, eval_pow, eval_X, eval_one]
  intro h0
  exact h (by linear_combination h0)

/-! ### `(X − 1)` times each `E_m` Coxeter polynomial is anti-reciprocal -/

/-- For every `m ≥ 4`, `(X − 1)·charpoly(c_{E_m})` has degree `m + 1` and is
anti-reciprocal at that degree. -/
theorem coxeter_E_antireciprocal (m : ℕ) (hm : 4 ≤ m) (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ a b : Fin m, A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≤ m - 4) ∨ ((a : ℕ) = m - 4 ∧ (b : ℕ) = m - 3) ∨
            ((a : ℕ) = m - 4 ∧ (b : ℕ) = m - 2) ∨ ((a : ℕ) = m - 2 ∧ (b : ℕ) = m - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≤ m - 4) ∨ ((b : ℕ) = m - 4 ∧ (a : ℕ) = m - 3) ∨
            ((b : ℕ) = m - 4 ∧ (a : ℕ) = m - 2) ∨ ((b : ℕ) = m - 2 ∧ (a : ℕ) = m - 1))
        then -1 else 0) :
    ((X - 1) * Matrix.charpoly ((List.finRange m).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod).natDegree = m + 1 ∧
    ((X - 1) * Matrix.charpoly ((List.finRange m).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod).reflect (m + 1)
      = -((X - 1) * Matrix.charpoly ((List.finRange m).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod) := by
  set c := ((List.finRange m).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod with hc
  have hbr := CoxeterBridge.coxeter_E_bridge_explicit m hm A hA
  rw [← hc] at hbr
  constructor
  · have hmon : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
    rw [hmon.natDegree_mul (Matrix.charpoly_monic c), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    have : (X - 1 : ℤ[X]).natDegree = 1 := by
      rw [← C_1, natDegree_X_sub_C]
    rw [this]; ring
  · rw [hbr]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rw [show k + 3 - 2 = k + 1 by omega, show k + 3 + 1 = k + 4 by omega]
    exact family_reflect k

/-! ### The `D_n` contrast -/

/-- Adjacency of the `D_{k+3}` star tree on ℕ indices `i < j`: long arm
`0, …, k` (center `k`), leaves `k + 1`, `k + 2`. -/
def adjD (k i j : ℕ) : Prop :=
  (j = i + 1 ∧ j ≤ k) ∨ (i = k ∧ j = k + 1) ∨ (i = k ∧ j = k + 2)

instance (k i j : ℕ) : Decidable (adjD k i j) := by unfold adjD; infer_instance

section StarD

variable {R : Type*} [CommRing R]

/-- `x • U + Uᵀ` for the `D_{k+3}` star tree. -/
def MD (x : R) (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) R := fun i j =>
  if (i : ℕ) = j then x + 1
  else if adjD k i j then -x
  else if adjD k j i then -1
  else 0

lemma adjD_succ (k i j : ℕ) : adjD (k + 1) (i + 1) (j + 1) ↔ adjD k i j := by
  unfold adjD; omega

lemma MD_shift (x : R) (k : ℕ) :
    (MD x (k + 1)).submatrix Fin.succ Fin.succ = MD x k := by
  ext i j
  simp only [submatrix_apply, MD, Fin.val_succ, adjD_succ]
  simp only [Nat.add_right_cancel_iff]

lemma MD_row0 (x : R) (k : ℕ) (hk : 1 ≤ k) (j : Fin (k + 3)) (hj : 2 ≤ (j : ℕ)) :
    MD x k 0 j = 0 := by
  simp only [MD, Fin.val_zero]
  have h1 : ¬ (0 = (j : ℕ)) := by omega
  have h2 : ¬ adjD k 0 j := by unfold adjD; omega
  have h3 : ¬ adjD k j 0 := by unfold adjD; omega
  simp [h1, h2, h3]

lemma MD_col0 (x : R) (k : ℕ) (hk : 1 ≤ k) (i : Fin (k + 3)) (hi : 2 ≤ (i : ℕ)) :
    MD x k i 0 = 0 := by
  simp only [MD, Fin.val_zero]
  have h1 : ¬ ((i : ℕ) = 0) := by omega
  have h2 : ¬ adjD k i 0 := by unfold adjD; omega
  have h3 : ¬ adjD k 0 i := by unfold adjD; omega
  simp [h1, h2, h3]

lemma MD_00 (x : R) (k : ℕ) : MD x k 0 0 = x + 1 := by simp [MD]

lemma MD_01 (x : R) (k : ℕ) (hk : 1 ≤ k) : MD x k 0 1 = -x := by
  have h : adjD k 0 1 := by unfold adjD; omega
  simp [MD, h]

lemma MD_10 (x : R) (k : ℕ) (hk : 1 ≤ k) : MD x k 1 0 = -1 := by
  have h1 : ¬ adjD k 1 0 := by unfold adjD; omega
  have h2 : adjD k 0 1 := by unfold adjD; omega
  simp [MD, h1, h2]

lemma detD_minor01 (x : R) (k : ℕ) :
    ((MD x (k + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = -(MD x k).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ => by
      rw [submatrix_apply, Fin.one_succAbove_zero,
        MD_col0 x (k + 2) (by omega) _ (by simp)]
      ring)]
  rw [add_zero, submatrix_apply, Fin.one_succAbove_zero, Fin.succAbove_zero,
    submatrix_submatrix, Fin.succ_zero_eq_one, MD_10 x (k + 2) (by omega)]
  have hf : (Fin.succAbove (1 : Fin (k + 2 + 3)) ∘ Fin.succ : Fin (k + 3) → Fin (k + 2 + 3))
      = Fin.succ ∘ Fin.succ := by
    funext j; simp
  rw [hf, ← submatrix_submatrix, MD_shift, MD_shift]
  simp

theorem detD_rec (x : R) (k : ℕ) :
    (MD x (k + 2)).det = (x + 1) * (MD x (k + 1)).det - x * (MD x k).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun j _ => by
      rw [MD_row0 x (k + 2) (by omega) _ (by simp)]
      ring)]
  rw [add_zero, Fin.succAbove_zero, MD_shift, MD_00, Fin.succ_zero_eq_one,
    MD_01 x (k + 2) (by omega), detD_minor01]
  simp
  ring

lemma MD0_eq (x : R) : MD x 0 = !![x + 1, -x, -x;
                                   -1, x + 1, 0;
                                   -1, 0, x + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MD, adjD]

lemma MD1_eq (x : R) : MD x 1 = !![x + 1, -x, 0, 0;
                                   -1, x + 1, -x, -x;
                                   0, -1, x + 1, 0;
                                   0, -1, 0, x + 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MD, adjD]

theorem detD0 (x : R) : (MD x 0).det = x ^ 3 + x ^ 2 + x + 1 := by
  rw [MD0_eq, det_fin_three]
  simp
  ring

theorem detD1 (x : R) : (MD x 1).det = x ^ 4 + x ^ 3 + x + 1 := by
  rw [MD1_eq, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_succ_row_zero, Fin.succAbove]
  ring

/-- `(x − 1)·det(x U + Uᵀ)` for `D_{k+3}` is `(x² − 1)(x^(k+2) + 1)`. -/
theorem detD_closed (x : R) (k : ℕ) :
    (x - 1) * (MD x k).det = (x ^ 2 - 1) * (x ^ (k + 2) + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [detD0]; ring
    | 1, _ => rw [detD1]; ring
    | k + 2, ih =>
      rw [detD_rec]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e : (x - 1) * ((x + 1) * (MD x (k + 1)).det - x * (MD x k).det)
          = (x + 1) * ((x - 1) * (MD x (k + 1)).det) - x * ((x - 1) * (MD x k).det) := by
        ring
      rw [e, h1, h0]
      ring

end StarD

/-- The generalized Cartan matrix of `D_{k+3}`. -/
def AD (k : ℕ) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ := fun a b =>
  if (a : ℕ) = b then 2
  else if adjD k a b ∨ adjD k b a then -1 else 0

lemma adjD_lt {k i j : ℕ} (h : adjD k i j) : i < j := by
  unfold adjD at h; omega

lemma AD_symm (k : ℕ) : (AD k)ᵀ = AD k := by
  ext a b
  simp only [transpose_apply, AD]
  by_cases h : (a : ℕ) = b
  · simp [h]
  · have h' : ¬ (b : ℕ) = a := fun e => h e.symm
    simp only [h, h', ite_false, or_comm]

lemma AD_diag (k : ℕ) (i : Fin (k + 3)) : AD k i i = 2 := by simp [AD]

lemma MD_eq (k : ℕ) :
    (X : Polynomial ℤ) • (CoxElt.Uup (AD k)).map C + ((CoxElt.Uup (AD k))ᵀ).map C
      = MD (X : Polynomial ℤ) k := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, transpose_apply,
    smul_eq_mul, CoxElt.Uup, MD, AD, Fin.lt_def, Fin.ext_iff]
  rcases lt_trichotomy (a : ℕ) b with h | h | h
  · have h1 : ¬ (b : ℕ) < a := by omega
    have h2 : ¬ (a : ℕ) = b := by omega
    have h3 : ¬ (b : ℕ) = a := by omega
    have h4 : ¬ adjD k b a := fun e => by have := adjD_lt e; omega
    by_cases h5 : adjD k a b <;> simp [h, h1, h2, h3, h4, h5]
  · simp [h]
  · have h1 : ¬ (a : ℕ) < b := by omega
    have h2 : ¬ (a : ℕ) = b := by omega
    have h3 : ¬ (b : ℕ) = a := by omega
    have h4 : ¬ adjD k a b := fun e => by have := adjD_lt e; omega
    by_cases h5 : adjD k b a <;> simp [h, h1, h2, h3, h4, h5]

/-- The `D_{k+3}` bridge in the internal indexing. -/
theorem coxeter_D_bridge_internal (k : ℕ) :
    (X - 1) * (CoxElt.cox (AD k)).charpoly = (X ^ 2 - 1) * (X ^ (k + 2) + 1) := by
  rw [CoxElt.charpoly_cox _ (AD_symm k) (AD_diag k), MD_eq, detD_closed]

lemma eq_AD (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hA : ∀ a b : Fin (k + 3), A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≤ k + 3 - 3) ∨ ((a : ℕ) = k + 3 - 3 ∧ (b : ℕ) = k + 3 - 2) ∨
            ((a : ℕ) = k + 3 - 3 ∧ (b : ℕ) = k + 3 - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≤ k + 3 - 3) ∨ ((b : ℕ) = k + 3 - 3 ∧ (a : ℕ) = k + 3 - 2) ∨
            ((b : ℕ) = k + 3 - 3 ∧ (a : ℕ) = k + 3 - 1))
        then -1 else 0) :
    A = AD k := by
  have h3 : k + 3 - 3 = k := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  have h1 : k + 3 - 1 = k + 2 := by omega
  ext a b
  rw [hA]
  simp only [AD, adjD, h3, h2, h1]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)

/-- **The `D_n` bridge.** For every `n ≥ 4`, with `A` the generalized Cartan
matrix of the star tree `D_n = T(2,2,n−2)` (long arm `0, …, n−4`, center
`n−3`, leaves `n−2`, `n−1`), the Coxeter element `s_0 s_1 ⋯ s_{n−1}`
satisfies `(X − 1)·charpoly = (X² − 1)(X^(n−1) + 1)`. -/
theorem coxeter_D_bridge (n : ℕ) (hn : 4 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ a b : Fin n, A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≤ n - 3) ∨ ((a : ℕ) = n - 3 ∧ (b : ℕ) = n - 2) ∨
            ((a : ℕ) = n - 3 ∧ (b : ℕ) = n - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≤ n - 3) ∨ ((b : ℕ) = n - 3 ∧ (a : ℕ) = n - 2) ∨
            ((b : ℕ) = n - 3 ∧ (a : ℕ) = n - 1))
        then -1 else 0) :
    (X - 1) * Matrix.charpoly ((List.finRange n).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod
      = (X ^ 2 - 1) * (X ^ (n - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hAk := eq_AD k A hA
  subst hAk
  rw [show k + 3 - 1 = k + 2 by omega]
  exact coxeter_D_bridge_internal k

/-- **Every eigenvalue of the `D_n` Coxeter element is on the unit circle.** -/
theorem coxeter_D_unit_circle (n : ℕ) (hn : 4 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ a b : Fin n, A a b =
      if (a : ℕ) = b then 2
      else if (((b : ℕ) = a + 1 ∧ (b : ℕ) ≤ n - 3) ∨ ((a : ℕ) = n - 3 ∧ (b : ℕ) = n - 2) ∨
            ((a : ℕ) = n - 3 ∧ (b : ℕ) = n - 1)) ∨
          (((a : ℕ) = b + 1 ∧ (a : ℕ) ≤ n - 3) ∨ ((b : ℕ) = n - 3 ∧ (a : ℕ) = n - 2) ∨
            ((b : ℕ) = n - 3 ∧ (a : ℕ) = n - 1))
        then -1 else 0)
    (z : ℂ) (hz : (Matrix.charpoly ((List.finRange n).map (fun i =>
        1 - Matrix.diagonal (fun b => if b = i then 1 else 0) * A)).prod).aeval z = 0) :
    ‖z‖ = 1 := by
  have h := congrArg (fun q => q.aeval z) (coxeter_D_bridge n hn A hA)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, hz, mul_zero] at h
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · have h2 : z ^ 2 = 1 := by linear_combination h1
    have h3 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, h2, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp h3
  · have h2 : z ^ (n - 1) = -1 := by linear_combination h1
    have h3 : ‖z‖ ^ (n - 1) = 1 := by rw [← norm_pow, h2, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h3

/-- The `D` seed `X² − 1` is its own reversal up to sign
(contrast `plastic_not_reciprocal`). -/
theorem d_seed_reverse {R : Type*} [CommRing R] [Nontrivial R] :
    (X ^ 2 - 1 : R[X]).reverse = -(X ^ 2 - 1) := by
  have hdeg : (X ^ 2 - 1 : R[X]).natDegree = 2 := by compute_degree!
  rw [reverse, hdeg, reflect_sub, reflect_monomial, reflect_one, revAt_le (by norm_num)]
  norm_num

end PlasticThreshold.CoxeterMirror
