module
public import Mathlib

@[expose] public section

/-! # The torsion eigenvalues of the plastic Coxeter family

Gross–Hironaka–McMullen, Theorem 1.1, in the hyperbolic range.
The proof eliminates the variable power by the three cyclotomic conjugacies
of Beukers–Smyth, Lemma 1(ii), then tests a single representative per order.
-/
namespace PlasticThreshold.Cyclotomic
open Polynomial
noncomputable section

def seed (z : ℂ) := z ^ 3 - z - 1
def companion (z : ℂ) := z ^ 3 + z ^ 2 - 1
def family (t : ℕ) (z : ℂ) := z ^ t * seed z + companion z

private lemma phi1 : cyclotomic 1 ℂ = X - 1 := by
  exact cyclotomic_one ℂ

private lemma phi2 : cyclotomic 2 ℂ = X + 1 := by
  exact cyclotomic_two ℂ

private lemma phi3 : cyclotomic 3 ℂ = X ^ 2 + X + 1 := by
  exact cyclotomic_three ℂ

private lemma phi4 : cyclotomic 4 ℂ = X ^ 2 + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 4) (by decide) ℂ
  rw [show Nat.divisors 4 = ({1, 2, 4} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2] at *
  linear_combination h

private lemma phi5 : cyclotomic 5 ℂ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 5) (by decide) ℂ
  rw [show Nat.divisors 5 = ({1, 5} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ)) (by simp only [cyclotomic_ne_zero, ne_eq, not_false_eq_true])
  rw [phi1] at *
  linear_combination h

private lemma phi6 : cyclotomic 6 ℂ = X ^ 2 - X + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 6) (by decide) ℂ
  rw [show Nat.divisors 6 = ({1, 2, 3, 6} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 3 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi3] at *
  linear_combination h

private lemma phi8 : cyclotomic 8 ℂ = X ^ 4 + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 8) (by decide) ℂ
  rw [show Nat.divisors 8 = ({1, 2, 4, 8} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 4 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi4] at *
  linear_combination h

private lemma phi9 : cyclotomic 9 ℂ = X ^ 6 + X ^ 3 + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 9) (by decide) ℂ
  rw [show Nat.divisors 9 = ({1, 3, 9} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 3 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi3] at *
  linear_combination h

private lemma phi10 : cyclotomic 10 ℂ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 10) (by decide) ℂ
  rw [show Nat.divisors 10 = ({1, 2, 5, 10} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 5 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi5] at *
  linear_combination h

private lemma phi12 : cyclotomic 12 ℂ = X ^ 4 - X ^ 2 + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 12) (by decide) ℂ
  rw [show Nat.divisors 12 = ({1, 2, 3, 4, 6, 12} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 3 ℂ) * (cyclotomic 4 ℂ) * (cyclotomic 6 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi3, phi4, phi6] at *
  linear_combination h

private lemma phi15 : cyclotomic 15 ℂ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 15) (by decide) ℂ
  rw [show Nat.divisors 15 = ({1, 3, 5, 15} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 3 ℂ) * (cyclotomic 5 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi3, phi5] at *
  linear_combination h

private lemma phi18 : cyclotomic 18 ℂ = X ^ 6 - X ^ 3 + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 18) (by decide) ℂ
  rw [show Nat.divisors 18 = ({1, 2, 3, 6, 9, 18} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 3 ℂ) * (cyclotomic 6 ℂ) * (cyclotomic 9 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi3, phi6, phi9] at *
  linear_combination h

private lemma phi30 : cyclotomic 30 ℂ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  have h := prod_cyclotomic_eq_X_pow_sub_one (n := 30) (by decide) ℂ
  rw [show Nat.divisors 30 = ({1, 2, 3, 5, 6, 10, 15, 30} : Finset ℕ) by decide] at h
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton] at h
  apply mul_left_cancel₀ (a := (cyclotomic 1 ℂ) * (cyclotomic 2 ℂ) * (cyclotomic 3 ℂ) * (cyclotomic 5 ℂ) * (cyclotomic 6 ℂ) * (cyclotomic 10 ℂ) * (cyclotomic 15 ℂ)) (by simp only [ne_eq, mul_eq_zero, cyclotomic_ne_zero, or_self, not_false_eq_true])
  rw [phi1, phi2, phi3, phi5, phi6, phi10, phi15] at *
  linear_combination h

private lemma same_order_eval {k t : ℕ} (hk : 0 < k) {z w : ℂ}
    (hz : IsPrimitiveRoot z k) (hw : IsPrimitiveRoot w k) (h : family t z = 0) :
    family t w = 0 := by
  let f : ℚ[X] := X ^ t * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1)
  have ev (u : ℂ) : aeval u f = family t u := by simp [f, family, seed, companion]
  have hd := (minpoly.dvd_iff.mp : minpoly ℚ w ∣ f → aeval w f = 0)
  apply (ev w).symm.trans
  apply hd
  rw [← cyclotomic_eq_minpoly_rat hw hk, cyclotomic_eq_minpoly_rat hz hk]
  exact minpoly.dvd_iff.mpr ((ev z).trans h)

private lemma conjugates {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k) :
    IsPrimitiveRoot (z ^ 2) k ∨ IsPrimitiveRoot (-(z ^ 2)) k ∨ IsPrimitiveRoot (-z) k := by
  by_cases he : 2 ∣ k
  · obtain ⟨j, rfl⟩ := he
    have hneg : z ^ j = -1 :=
      (hz.pow hk (show 2 * j = j * 2 by omega)).eq_neg_one_of_two_right
    by_cases hj : 2 ∣ j
    · right; right
      have hc : (j+1).Coprime (2*j) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm, by simp⟩
      simpa [pow_succ, hneg] using hz.pow_of_coprime (j+1) hc
    · right; left
      have hc : (j+2).Coprime (2*j) := Nat.coprime_mul_iff_right.mpr
        ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
         Nat.coprime_self_add_left.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hj)⟩
      simpa [pow_add, hneg] using hz.pow_of_coprime (j+2) hc
  · exact Or.inl (hz.pow_of_coprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr he))

private lemma factor_order {k d : ℕ} [NeZero (d : ℂ)] {z : ℂ}
    (hz : IsPrimitiveRoot z k) (h : (cyclotomic d ℂ).eval z = 0) : k = d :=
  hz.unique (isRoot_cyclotomic_iff.mp h)

private lemma square_elim {t : ℕ} {a z : ℂ} (h : family t z = 0)
    (hy : family t (a * z ^ 2) = 0) :
    a^t * companion z ^ 2 * seed (a * z ^ 2) + companion (a * z ^ 2) * seed z ^ 2 = 0 := by
  unfold family at h hy
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 t, pow_mul] at hy
  linear_combination (seed z)^2 * hy +
    (a^t * seed (a*z^2) * (companion z - z^t * seed z)) * h

private lemma neg_elim {t : ℕ} {z : ℂ} (h : family t z = 0) (hy : family t (-z) = 0) :
    -((-1:ℂ)^t) * companion z * seed (-z) + companion (-z) * seed z = 0 := by
  unfold family at h hy
  rw [neg_eq_neg_one_mul z, mul_pow] at hy
  simp only [neg_one_mul] at hy
  linear_combination seed z * hy - (-1:ℂ)^t * seed (-z) * h

/-- The five eliminants constrain every torsion zero, independently of the exponent. -/
private lemma possible_order {k t : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (h : family t z = 0) : k ∈ ({1, 2, 3, 5, 8, 12, 18, 30} : Finset ℕ) := by
  classical
  by_contra hn
  have nz (d : ℕ) [NeZero (d : ℂ)] (hd : d ∈ ({1, 2, 3, 5, 8, 12, 18, 30} : Finset ℕ)) :
      (cyclotomic d ℂ).eval z ≠ 0 := fun he => hn ((factor_order hz he) ▸ hd)
  have hz0 := (hz.isUnit hk.ne').ne_zero
  rcases conjugates hk hz with hw | hw | hw
  · have hy := same_order_eval hk hz hw h
    have e := square_elim (a := 1) h (by simpa using hy)
    simp only [one_pow, one_mul] at e
    have bad : 2 * ((cyclotomic 1 ℂ).eval z) ^ 3 * ((cyclotomic 2 ℂ).eval z) * ((cyclotomic 3 ℂ).eval z) ^ 2 * ((cyclotomic 5 ℂ).eval z) = 0 := by
      rw [phi1, phi2, phi3, phi5]
      simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one]
      unfold companion seed at e
      linear_combination e
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 (nz 1 (by decide)))) (nz 2 (by decide))) (pow_ne_zero 2 (nz 3 (by decide)))) (nz 5 (by decide))) bad
  · have hy := same_order_eval hk hz hw h
    have e := square_elim (a := -1) h (by simpa using hy)
    simp only [neg_one_mul] at e
    rcases neg_one_pow_eq_or ℂ t with ht | ht
    · rw [ht] at e
      have bad : -(2 * ((cyclotomic 12 ℂ).eval z) * ((cyclotomic 30 ℂ).eval z)) = 0 := by
        rw [phi12, phi30]
        simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one]
        unfold companion seed at e
        linear_combination e
      exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (nz 12 (by decide))) (nz 30 (by decide)))) bad
    · rw [ht] at e
      have bad : 2 * z * ((cyclotomic 1 ℂ).eval z) * ((cyclotomic 2 ℂ).eval z) ^ 3 * ((cyclotomic 18 ℂ).eval z) = 0 := by
        rw [phi1, phi2, phi18]
        simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one]
        unfold companion seed at e
        linear_combination e
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hz0) (nz 1 (by decide))) (pow_ne_zero 3 (nz 2 (by decide)))) (nz 18 (by decide))) bad
  · have hy := same_order_eval hk hz hw h
    have e := neg_elim h hy
    rcases neg_one_pow_eq_or ℂ t with ht | ht
    · rw [ht] at e
      have bad : 2 * z * ((cyclotomic 12 ℂ).eval z) = 0 := by
        rw [phi12]
        simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one]
        unfold companion seed at e
        linear_combination e
      exact (mul_ne_zero (mul_ne_zero two_ne_zero hz0) (nz 12 (by decide))) bad
    · rw [ht] at e
      have bad : -(2 * ((cyclotomic 1 ℂ).eval z) * ((cyclotomic 2 ℂ).eval z) * ((cyclotomic 8 ℂ).eval z)) = 0 := by
        rw [phi1, phi2, phi8]
        simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one]
        unfold companion seed at e
        linear_combination e
      exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (nz 1 (by decide))) (nz 2 (by decide))) (nz 8 (by decide)))) bad

/-- A single residue determines each order because the two seeds are coprime. -/
private lemma periodic_test {k b t : ℕ} (hk : 0 < k) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (hb : b < k) (base : family b z = 0) : family t z = 0 ↔ t % k = b := by
  have hn : seed z ≠ 0 := by
    intro hp
    have hr : companion z = 0 := by simpa [family, hp] using base
    unfold seed at hp
    unfold companion at hr
    apply one_ne_zero (α := ℂ)
    linear_combination -z * hp + (z - 1) * hr
  have hpow : z ^ (t % k) = z ^ t := by rw [hz.eq_orderOf, pow_mod_orderOf]
  constructor
  · intro h
    apply hz.pow_inj (Nat.mod_lt t hk) hb
    rw [hpow]
    apply mul_right_cancel₀ hn
    unfold family at h base
    linear_combination h - base
  · intro h
    unfold family at base ⊢
    rw [← hpow, h]
    exact base

/-- Rank conditions of Gross–Hironaka–McMullen, Theorem 1.1. -/
def RankCondition (m k : ℕ) : Prop :=
  (k = 2 ∧ m % 2 = 1) ∨ (k = 3 ∧ m % 3 = 0) ∨ (k = 5 ∧ m % 5 = 4) ∨
  (k = 8 ∧ m % 8 = 5) ∨ (k = 12 ∧ m % 12 = 6) ∨
  (k = 18 ∧ m % 18 = 7) ∨ (k = 30 ∧ m % 30 = 8)

private lemma base2 {z : ℂ} (hz : IsPrimitiveRoot z 2) : family 1 z = 0 := by
  have h : (cyclotomic 2 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi2] at h
  simp only [eval_X, eval_add, eval_one] at h
  unfold family seed companion
  linear_combination (z - 1) * (z^2 + z + 1) * h

private lemma base3 {z : ℂ} (hz : IsPrimitiveRoot z 3) : family 1 z = 0 := by
  have h : (cyclotomic 3 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi3] at h
  simp only [eval_pow, eval_X, eval_add, eval_one] at h
  unfold family seed companion
  linear_combination (z - 1) * (z + 1) * h

private lemma base5 {z : ℂ} (hz : IsPrimitiveRoot z 5) : family 2 z = 0 := by
  have h : (cyclotomic 5 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi5] at h
  simp only [eval_pow, eval_X, eval_add, eval_one] at h
  unfold family seed companion
  linear_combination (z - 1) * h

private lemma base8 {z : ℂ} (hz : IsPrimitiveRoot z 8) : family 3 z = 0 := by
  have h : (cyclotomic 8 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi8] at h
  simp only [eval_pow, eval_X, eval_add, eval_one] at h
  unfold family seed companion
  linear_combination (z - 1) * (z+1) * h

private lemma base12 {z : ℂ} (hz : IsPrimitiveRoot z 12) : family 4 z = 0 := by
  have h : (cyclotomic 12 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi12] at h
  simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one] at h
  unfold family seed companion
  linear_combination (z-1) * (z^2+z+1) * h

private lemma base18 {z : ℂ} (hz : IsPrimitiveRoot z 18) : family 5 z = 0 := by
  have h : (cyclotomic 18 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi18] at h
  simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one] at h
  unfold family seed companion
  linear_combination (z-1) * (z+1) * h

private lemma base30 {z : ℂ} (hz : IsPrimitiveRoot z 30) : family 6 z = 0 := by
  have h : (cyclotomic 30 ℂ).eval z = 0 := hz.isRoot_cyclotomic (by decide)
  rw [phi30] at h
  simp only [eval_pow, eval_X, eval_add, eval_sub, eval_one] at h
  unfold family seed companion
  linear_combination (z-1) * h


set_option maxHeartbeats 800000 in
theorem torsion_iff {k m : ℕ} (hm : 10 ≤ m) (hk : 0 < k) {z : ℂ}
    (hz : IsPrimitiveRoot z k) : family (m-2) z = 0 ↔ k = 1 ∨ RankCondition m k := by
  by_cases h : k ∈ ({1, 2, 3, 5, 8, 12, 18, 30} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := IsPrimitiveRoot.one_right_iff.mp hz
      subst z
      simp [family, seed, companion]
    · rw [periodic_test hk hz (by decide : 1 < 2) (base2 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 1 < 3) (base3 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 2 < 5) (base5 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 3 < 8) (base8 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 4 < 12) (base12 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 5 < 18) (base18 hz)]
      norm_num [RankCondition]
      omega
    · rw [periodic_test hk hz (by decide : 6 < 30) (base30 hz)]
      norm_num [RankCondition]
      omega
  · constructor
    · intro hf
      exact (h (possible_order hk hz hf)).elim
    · intro hc
      unfold RankCondition at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega

end
end PlasticThreshold.Cyclotomic
