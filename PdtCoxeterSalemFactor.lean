module
public import PdtCoxeterCyclotomic
public import PdtCoxeterSpectral

@[expose] public section

/-! # The Salem minimal polynomial in the hyperbolic E family

Classify the cyclotomic part by rank, and identify the entire remaining
monic factor, including multiplicities, with the minimal polynomial.
-/
namespace PlasticThreshold.Cyclotomic
open Polynomial
noncomputable section

instance (m k : ℕ) : Decidable (RankCondition m k) := by unfold RankCondition; infer_instance

def orders (m : ℕ) : Finset ℕ := (Nat.divisors 360).filter (RankCondition m)

def part (m : ℕ) (R : Type*) [CommRing R] : R[X] :=
  ∏ k ∈ orders m, cyclotomic k R

lemma mem_orders {m k : ℕ} : k ∈ orders m ↔ RankCondition m k := by
  simp only [orders, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  unfold RankCondition at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

lemma part_monic (m : ℕ) (R : Type*) [CommRing R] : (part m R).Monic :=
  monic_prod_of_monic _ _ fun i _ => cyclotomic.monic i R

lemma part_map (m : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (part m R).map f = part m S := by simp [part, Polynomial.map_prod, map_cyclotomic]

lemma part_dvd (m : ℕ) : part m ℂ ∣ (X ^ 360 - 1 : ℂ[X]) := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one (n := 360) (by decide) ℂ]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun d => cyclotomic d ℂ) (Finset.filter_subset ..)

lemma part_roots {m : ℕ} {z : ℂ} : z ∈ (part m ℂ).roots ↔
    ∃ k, RankCondition m k ∧ IsPrimitiveRoot z k := by
  rw [mem_roots (part_monic m ℂ).ne_zero, part, isRoot_prod]
  constructor
  · rintro ⟨k, hk, hz⟩
    have hpos := Nat.pos_of_mem_divisors (Finset.filter_subset _ _ hk)
    have : NeZero (k : ℂ) := ⟨Nat.cast_ne_zero.mpr hpos.ne'⟩
    exact ⟨k, mem_orders.mp hk, isRoot_cyclotomic_iff.mp hz⟩
  · rintro ⟨k, hk, hz⟩
    have hm := mem_orders.mpr hk
    exact ⟨k, hm, hz.isRoot_cyclotomic (Nat.pos_of_mem_divisors (Finset.filter_subset _ _ hm))⟩

private lemma measure_one {p : ℤ[X]} (hp : p.Monic)
    (hu : ∀ z ∈ p.aroots ℂ, ‖z‖ = 1) : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hp.map _).leadingCoeff, norm_one, one_mul]
  apply Multiset.prod_eq_one
  intro a ha
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
  simp [hu z hz]

private lemma factor_from_torsion {m : ℕ} {E : ℤ[X]} (hE : E.Monic) {lam : ℝ}
    (hlt : 1 < lam) (hint : IsIntegral ℤ lam) (hroot : aeval lam E = 0)
    (hinv : aeval ((lam : ℂ)⁻¹) (minpoly ℚ lam) = 0)
    (hspec : ∀ z ∈ E.aroots ℂ, ‖z‖ = 1 ∨ z = (lam : ℂ) ∨ z = (lam : ℂ)⁻¹)
    (hsimple : (E.aroots ℂ).Nodup)
    (htors : ∀ {k : ℕ} {z : ℂ}, 0 < k → IsPrimitiveRoot z k →
      (z ∈ E.aroots ℂ ↔ RankCondition m k)) :
    E.map (Int.castRingHom ℚ) = minpoly ℚ lam * part m ℚ := by
  classical
  let M := minpoly ℤ lam
  have hM : M.Monic := minpoly.monic hint
  obtain ⟨q, hq⟩ : M ∣ E := minpoly.isIntegrallyClosed_dvd hint hroot
  have hqm : q.Monic := hM.of_mul_monic_left (hq ▸ hE)
  have hsum : E.aroots ℂ = M.aroots ℂ + q.aroots ℂ := by
    rw [hq, aroots_mul (mul_ne_zero hM.ne_zero hqm.ne_zero)]
  have hd := Multiset.nodup_add.mp (hsum ▸ hsimple)
  have hmap : M.map (Int.castRingHom ℚ) = minpoly ℚ lam :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  have hrootM : (lam : ℂ) ∈ M.aroots ℂ := by
    apply (mem_aroots').mpr
    refine ⟨(hM.map _).ne_zero, ?_⟩
    change aeval (algebraMap ℝ ℂ lam) M = 0
    rw [aeval_algebraMap_apply, show aeval lam M = 0 from minpoly.aeval ℤ lam, map_zero]
  have hinvM : (lam : ℂ)⁻¹ ∈ M.aroots ℂ := by
    apply (mem_aroots').mpr
    refine ⟨(hM.map _).ne_zero, ?_⟩
    rw [← hmap] at hinv
    have hf : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := Subsingleton.elim _ _
    simpa only [aeval_def, eval₂_map, hf] using hinv
  have hunit (z : ℂ) (hz : z ∈ q.aroots ℂ) : ‖z‖ = 1 := by
    have h := hspec z (hsum ▸ Multiset.mem_add.mpr (Or.inr hz))
    rcases h with h | rfl | rfl
    · exact h
    · exact (Multiset.disjoint_left.mp hd.2.2 hrootM hz).elim
    · exact (Multiset.disjoint_left.mp hd.2.2 hinvM hz).elim
  have hqK : q.map (Int.castRingHom ℂ) = part m ℂ := by
    apply eq_of_monic_of_associated (hqm.map _) (part_monic m ℂ)
    apply (IsAlgClosed.associated_iff_roots_eq_roots (hqm.map _).ne_zero (part_monic m ℂ).ne_zero).mpr
    have hsep : (X ^ 360 - 1 : ℂ[X]).Separable := by
      simpa using (separable_X_pow_sub_C (n := 360) (1 : ℂ) (by norm_num) one_ne_zero)
    apply (Multiset.Nodup.ext hd.2.1 (nodup_roots (hsep.of_dvd (part_dvd m)))).mpr
    intro z
    rw [part_roots]
    constructor
    · intro hz
      have hnorm := hunit z hz
      have hz0 : z ≠ 0 := by intro he; simp [he] at hnorm
      obtain ⟨n, hn, he⟩ := pow_eq_one_of_mahlerMeasure_eq_one (measure_one hqm hunit) hz0 hz
      have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩
      have hprim := IsPrimitiveRoot.orderOf z
      exact ⟨orderOf z, (htors hfin.orderOf_pos hprim).mp (hsum ▸ Multiset.mem_add.mpr (Or.inr hz)), hprim⟩
    · rintro ⟨k, hk, hz⟩
      have hpos := Nat.pos_of_mem_divisors (Finset.filter_subset _ _ (mem_orders.mpr hk))
      have he := (htors hpos hz).mpr hk
      rw [hsum, Multiset.mem_add] at he
      refine he.resolve_left fun hzM => ?_
      have hdvd : cyclotomic k ℤ ∣ M := by
        rw [cyclotomic_eq_minpoly hz hpos]
        exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hpos) (mem_aroots'.mp hzM).2
      have hass := (cyclotomic.irreducible hpos).associated_of_dvd (minpoly.irreducible hint) hdvd
      have heq := eq_of_monic_of_associated (cyclotomic.monic k ℤ) hM hass
      have hcycl : aeval lam (cyclotomic k ℤ) = 0 := heq ▸ minpoly.aeval ℤ lam
      have hpow : aeval lam (X ^ k - 1 : ℤ[X]) = 0 :=
        (map_dvd (aeval lam) (cyclotomic.dvd_X_pow_sub_one k ℤ)) |>.elim
          fun c hc => by simp [hc, hcycl]
      simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hpow
      exact (ne_of_gt (one_lt_pow₀ hlt hpos.ne')) hpow
  have hqZ : q = part m ℤ := Polynomial.map_injective _ (Int.castRingHom ℂ).injective_int
    (hqK.trans (part_map m (Int.castRingHom ℂ)).symm)
  rw [hq, hqZ, Polynomial.map_mul, hmap, part_map]

/-- Apply the factorization to the polynomial determined uniquely by the Coxeter
bridge. Its numerator has a simple root at one, which cancels on division. -/
theorem salem_factor {m : ℕ} (hm : 10 ≤ m) {E : ℤ[X]} (hE : E.Monic)
    (hbr : (X - 1) * E = X ^ (m - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1))
    {rho : ℝ} (hrho : rho ^ 3 = rho + 1) :
    E.map (Int.castRingHom ℚ) = minpoly ℚ (PDT.SalemFamily.lam (m - 3) rho) * part m ℚ := by
  let lam := PDT.SalemFamily.lam (m - 3) rho
  have hn : 7 ≤ m - 3 := by omega
  have hk : m - 3 + 1 = m - 2 := by omega
  obtain ⟨hlt, hint, _, _, hinv⟩ := CoxeterSpectral.coxeter_E_salem hrho m hm
  have hreal := PDT.SalemFamily.lam_root hrho hn
  change lam ^ (m - 3 + 1) * (lam ^ 3 - lam - 1) + (lam ^ 3 + lam ^ 2 - 1) = 0 at hreal
  rw [hk] at hreal
  have hroot : aeval lam E = 0 := by
    have h := congrArg (aeval lam) hbr
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, hreal] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (ne_of_gt hlt))
  obtain ⟨inside, hi, hcon, hfac⟩ := PDT.SalemInstances.plastic_pattern rho hrho
  have hQ := PDT.SalemInstances.plastic_Qmap rho inside hfac
  let N := (X - 1 : ℤ[X]) * E
  have hid : N.map (Int.castRingHom ℂ) = PDT.SalemMinus.Rm rho inside (m - 2) := by
    change ((X - 1) * E).map _ = _
    rw [hbr]
    simpa only [sub_neg_eq_add] using
      PDT.SalemMinus.family_map_C_minus (X ^ 3 - X - 1) rho inside hfac _ hQ (m - 2)
  have heval (z : ℂ) : (N.map (Int.castRingHom ℂ)).eval z = family (m - 2) z := by
    change (((X - 1) * E).map _).eval z = _
    rw [hbr]
    simp [family, seed, companion]
  have hzero : (PDT.SalemMinus.Rm rho inside (m - 2)).eval (lam : ℂ) = 0 := by
    rw [← hid, heval]
    unfold family seed companion
    exact_mod_cast hreal
  obtain ⟨hnd, htri⟩ := PDT.SalemMinus.roots_nodup_and_trichotomy_minus rho inside
    (PDT.SalemFamily.one_lt_of_cubic hrho) hi hcon (m - 2) (by omega) (by omega) lam hlt hzero
  have hnroots : N.aroots ℂ = {1} + E.aroots ℂ := by
    rw [show N = (X - C 1) * E by simp [N], aroots_mul (mul_ne_zero (X_sub_C_ne_zero _) hE.ne_zero),
      aroots_X_sub_C, map_one]
  rw [← hid] at hnd
  change (N.aroots ℂ).Nodup at hnd
  rw [hnroots, Multiset.nodup_add] at hnd
  have hN := mul_ne_zero (show (X - 1 : ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : ℤ)) hE.ne_zero
  have hnmem (z : ℂ) : z ∈ N.aroots ℂ ↔ family (m - 2) z = 0 := by
    change z ∈ (N.map (Int.castRingHom ℂ)).roots ↔ _
    have hNm : N.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).mpr hN
    rw [mem_roots hNm,
      IsRoot.def, heval]
  refine factor_from_torsion hE hlt hint hroot hinv ?_ hnd.2.1 ?_
  · intro z hz
    apply htri
    rw [← hid, heval, ← hnmem, hnroots, Multiset.mem_add]
    exact Or.inr hz
  · intro k z hpos hz
    by_cases h1 : k = 1
    · subst k
      have := IsPrimitiveRoot.one_right_iff.mp hz
      subst z
      have hnot := Multiset.disjoint_left.mp hnd.2.2 (Multiset.mem_singleton_self (1 : ℂ))
      simp [hnot, RankCondition]
    · have hz1 : z ≠ 1 := by
        rintro rfl
        exact h1 (IsPrimitiveRoot.one_left_iff.mp hz)
      have h := (hnmem z).trans (torsion_iff hm hpos hz)
      simpa [hnroots, hz1, h1] using h

def IrreducibleRank (m : ℕ) : Prop :=
  m % 30 ∈ ({2, 10, 16, 20, 22, 26, 28} : Finset ℕ)

private lemma empty_iff (m : ℕ) : orders m = ∅ ↔ IrreducibleRank m := by
  -- The exceptional orders 8 and 18 give odd ranks, and 12 gives ranks
  -- divisible by three. Only the residue tests modulo 2, 3, 5 and 30 remain.
  have h : orders m = ∅ ↔
      m % 2 ≠ 1 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 4 ∧ m % 30 ≠ 8 := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [mem_orders]
    constructor
    · intro ha
      exact ⟨fun h => ha 2 (Or.inl ⟨rfl, h⟩), fun h => ha 3 (Or.inr (Or.inl ⟨rfl, h⟩)),
        fun h => ha 5 (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))),
        fun h => ha 30 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))))))⟩
    · intro ha k hk
      unfold RankCondition at hk
      omega
  rw [h]
  have h2 := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 30)
  have h3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 30)
  have h5 := Nat.mod_mod_of_dvd m (by decide : 5 ∣ 30)
  rw [← h2, ← h3, ← h5]
  have finite_check : ∀ a : Fin 30, (a.val % 2 ≠ 1 ∧ a.val % 3 ≠ 0 ∧
      a.val % 5 ≠ 4 ∧ a.val ≠ 8) ↔ a.val ∈ ({2, 10, 16, 20, 22, 26, 28} : Finset ℕ) := by decide
  exact finite_check ⟨_, Nat.mod_lt m (by decide)⟩

/-- Seven residue classes give the full minimal polynomial. -/
theorem irreducible_iff {m : ℕ} (hm : 10 ≤ m) {E : ℤ[X]} (hE : E.Monic)
    (hbr : (X - 1) * E = X ^ (m - 2) * (X ^ 3 - X - 1) + (X ^ 3 + X ^ 2 - 1))
    {rho : ℝ} (hrho : rho ^ 3 = rho + 1) :
    Irreducible (E.map (Int.castRingHom ℚ)) ↔ IrreducibleRank m := by
  have hfac := salem_factor hm hE hbr hrho
  obtain ⟨_, hi, _, _, _⟩ := CoxeterSpectral.coxeter_E_salem hrho m hm
  have hM := minpoly.irreducible (hi.tower_top (A := ℚ))
  rw [hfac, ← empty_iff]
  constructor
  · intro hirr
    have hu := (hirr.isUnit_or_isUnit rfl).resolve_left hM.not_isUnit
    by_contra he
    obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hd : cyclotomic k ℚ ∣ part m ℚ := Finset.dvd_prod_of_mem _ hk
    have hpos := Nat.pos_of_mem_divisors (Finset.filter_subset _ _ hk)
    exact (cyclotomic.irreducible_rat hpos).not_isUnit (isUnit_of_dvd_unit hd hu)
  · intro he
    simpa [part, he] using hM

end
end PlasticThreshold.Cyclotomic
