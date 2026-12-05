module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushka Tonapi and Dana Paquin,
   "On Coprime-Preserving Transformations and Dynamic Coprime Labeling" ("Dynamic Coprime
   Labeling: A Novel Framework for Time-Sensitive Networks"), arXiv:2603.22552 (v1),
   https://arxiv.org/abs/2603.22552v1. Original paper copyright (c) 2026 Anushka Tonapi and Dana
   Paquin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_22552.Defs

/-!
# Transformation Families, Periodicity Dichotomy, and Power-Map Dynamics

This module develops the coprime-preserving transformation families, periodicity and boundedness
dichotomy, existence equivalences, general power-map dynamics, and edge-coprimality verification
results from Anushka Tonapi and Dana Paquin, *Dynamic Coprime Labeling: A Novel Framework for
Time-Sensitive Networks* (`arXiv:2603.22552v1`, `Tonapi.tex`), verified under standard Lean
axioms:

1. **Power maps (`Tonapi.tex`, Lemma 4.8)**:
   Greatest-common-divisor power identities `nat_gcd_pow_eq_pow_gcd` and `gcd_pow_eq_pow_gcd`,
   global coprime preservation `isCoprimePreserving_powerDCLMap` for `x ↦ x ^ k` (`k : ℕ`),
   injectivity `powerDCLMap_injective` for `1 ≤ k`, and failure of injectivity at `k = 0`.
2. **Prime-enumeration maps and additive shifts (`Tonapi.tex`, Remark 3.6(1))**:
   The `1`-indexed prime map `nthPrimeDCLMap` (`x ↦ p_x`), its failure of diagonal coprime
   preservation at `(1, 1)` (`not_isCoprimePreserving_nthPrimeDCLMap`), the repaired unit-fixed
   variant `unitFixedPrimeDCLMap` (`isCoprimePreserving_unitFixedPrimeDCLMap`), dynamic coprime
   evolution `isDynamicCoprimeLabeling_nthPrimeDCLMap` on simple graphs, and universal failure of
   coprime preservation for additive shifts `x ↦ x + c`.
3. **Figure 1 and periodicity vs. unboundedness (`Tonapi.tex`, Figure 1, Definitions 3.3, 3.5)**:
   Explicit `P_4` prime labeling `figureOnePathFourValues`, sufficient criteria
   `isPeriodicDCL_of_bijOn_finite` and `isUnboundedDCL_of_injective_of_not_bijOn_finite` (with a
   non-vacuity witness on `pathGraph 2`), divergence `IsUnboundedDCL.exists_gt`, and the
   finite-graph characterization `isPeriodicDCL_iff_finite_and_bijOn`.
4. **Existence equivalence, `x ↦ x ^ k` evolution, and verification (`Tonapi.tex`, Theorem 4.1,
   Lemma 4.9, Remark 4.10, Remark 5.2)**:
   Equivalence between dynamic and static coprime labelings
   (`exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling`), closed-form power-map evolution
   `isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap` with period-`1` stationarity at `k = 1`
   and unboundedness for `2 ≤ k`, and scoped finite-horizon decidability
   `instDecidableBoundedEdgeCoprimality`.
-/

public section

namespace Papers.arxiv_2603_22552

open SimpleGraph

/-! ### 1. Power Maps and Greatest-Common-Divisor Identities -/

/-- For all natural numbers `a, b, k : ℕ`, `gcd(a^k, b^k) = gcd(a, b)^k`. -/
theorem nat_gcd_pow_eq_pow_gcd (a b k : ℕ) : Nat.gcd (a ^ k) (b ^ k) = (Nat.gcd a b) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rcases eq_or_ne (Nat.gcd a b) 0 with hd | hd
  · obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hd
    simp [zero_pow hk]
  · set d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have ha : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hb : d * (b / d) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hcop : Nat.Coprime (a / d) (b / d) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hmul : d * Nat.gcd (a / d) (b / d) = d * 1 := by
        rw [← Nat.gcd_mul_left, ha, hb, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    rw [← ha, ← hb, mul_pow, mul_pow, Nat.gcd_mul_left, (hcop.pow k k).gcd_eq_one, mul_one]

/-- For all positive integers `a, b : ℕ+` and exponents `k : ℕ`, `(a^k).gcd (b^k) = (a.gcd b)^k`. -/
theorem gcd_pow_eq_pow_gcd (a b : ℕ+) (k : ℕ) : (a ^ k).gcd (b ^ k) = (a.gcd b) ^ k := by
  apply PNat.eq
  rw [PNat.gcd_coe, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.gcd_coe]
  exact nat_gcd_pow_eq_pow_gcd (a : ℕ) (b : ℕ) k

/-- Lemma 4.8: for every `k : ℕ`, the power map `powerDCLMap k`
(`x ↦ x ^ k`) is coprime-preserving on `ℕ+`. -/
theorem isCoprimePreserving_powerDCLMap (k : ℕ) : IsCoprimePreserving (powerDCLMap k) := by
  rw [isCoprimePreserving_iff]
  intro a b hab
  rw [powerDCLMap_apply, powerDCLMap_apply, ← PNat.coprime_coe, PNat.pow_coe, PNat.pow_coe]
  exact (PNat.coprime_coe.mpr hab).pow k k

/-- For every `k ≥ 1`, the power map `powerDCLMap k` is injective on `ℕ+`. -/
theorem powerDCLMap_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (powerDCLMap k) := by
  intro a b hab
  have hval : (a : ℕ) ^ k = (b : ℕ) ^ k := by
    simpa [coe_powerDCLMap] using congrArg PNat.val hab
  exact PNat.eq (Nat.pow_left_injective (by omega : k ≠ 0) hval)

/-- At exponent `k = 0`, `powerDCLMap 0` sends every input to `1` and is not injective. -/
theorem not_injective_powerDCLMap_zero : ¬ Function.Injective (powerDCLMap 0) := by
  intro hinj
  exact absurd (congrArg PNat.val (hinj (show powerDCLMap 0 1 = powerDCLMap 0 2 by simp)))
    (by decide)

/-- For every `k ≥ 1`, `powerDCLMap k` is both injective and coprime-preserving. -/
theorem injective_and_isCoprimePreserving_powerDCLMap {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (powerDCLMap k) ∧ IsCoprimePreserving (powerDCLMap k) :=
  ⟨powerDCLMap_injective hk, isCoprimePreserving_powerDCLMap k⟩

/-! ### 2. Prime-Enumeration Maps and Additive Shifts (`Tonapi.tex`, Remark 3.6(1)) -/

/-- The `1`-indexed prime-enumeration map `x ↦ p_x` on `ℕ+`, sending `1 ↦ 2, 2 ↦ 3, 3 ↦ 5, ...`
via `nthPrimePNat ((x : ℕ) - 1)` (`Tonapi.tex`, Remark 3.6(1)). -/
noncomputable def nthPrimeDCLMap (x : ℕ+) : ℕ+ :=
  nthPrimePNat ((x : ℕ) - 1)

theorem nthPrimeDCLMap_def (x : ℕ+) :
    nthPrimeDCLMap x = nthPrimePNat ((x : ℕ) - 1) := by rfl

/-- The prime-enumeration map `nthPrimeDCLMap` is injective on `ℕ+`. -/
theorem nthPrimeDCLMap_injective : Function.Injective nthPrimeDCLMap := by
  intro a b hab
  have hidx := nthPrimePNat_injective hab
  have ha := a.pos
  have hb := b.pos
  exact PNat.eq (by omega)

@[simp, grind =] theorem nthPrimeDCLMap_inj {a b : ℕ+} :
    nthPrimeDCLMap a = nthPrimeDCLMap b ↔ a = b := nthPrimeDCLMap_injective.eq_iff

/-- Distinct positive integers map to distinct (hence coprime) primes under `nthPrimeDCLMap`. -/
theorem coprime_nthPrimeDCLMap_of_ne {a b : ℕ+} (hne : a ≠ b) :
    (nthPrimeDCLMap a).Coprime (nthPrimeDCLMap b) := by
  rw [nthPrimeDCLMap_def, nthPrimeDCLMap_def, coprime_nthPrimePNat_iff]
  intro hidx
  have ha := a.pos
  have hb := b.pos
  exact hne (PNat.eq (by omega))

/-- Because `nthPrimeDCLMap 1 = 2 ≠ 1`, `nthPrimeDCLMap` fails `IsCoprimePreserving` on `(1, 1)`
(`Tonapi.tex`, Remark 3.6(1)). -/
theorem not_isCoprimePreserving_nthPrimeDCLMap : ¬ IsCoprimePreserving nthPrimeDCLMap := by
  intro hg
  have hge : 2 ≤ (nthPrimeDCLMap 1 : ℕ) := two_le_coe_nthPrimePNat 0
  rw [hg.map_one] at hge
  exact absurd hge (by decide)

/-- Unit-fixed prime-enumeration map on `ℕ+`, fixing `1 ↦ 1` and sending `x ≥ 2` to
`nthPrimePNat ((x : ℕ) - 2)`. -/
noncomputable def unitFixedPrimeDCLMap (x : ℕ+) : ℕ+ :=
  if x = 1 then 1 else nthPrimePNat ((x : ℕ) - 2)

theorem unitFixedPrimeDCLMap_def (x : ℕ+) :
    unitFixedPrimeDCLMap x = if x = 1 then 1 else nthPrimePNat ((x : ℕ) - 2) := by rfl

@[simp, grind =] theorem unitFixedPrimeDCLMap_one : unitFixedPrimeDCLMap 1 = 1 := by rfl

theorem unitFixedPrimeDCLMap_of_ne_one {x : ℕ+} (hx : x ≠ 1) :
    unitFixedPrimeDCLMap x = nthPrimePNat ((x : ℕ) - 2) := by
  simp [unitFixedPrimeDCLMap_def, hx]

private lemma two_le_coe_of_ne_one {a : ℕ+} (ha : a ≠ 1) : 2 ≤ (a : ℕ) := by
  have hapos := a.pos
  have hane : (a : ℕ) ≠ 1 := fun h ↦ ha (PNat.eq h)
  omega

/-- `unitFixedPrimeDCLMap` is injective on `ℕ+`. -/
theorem unitFixedPrimeDCLMap_injective : Function.Injective unitFixedPrimeDCLMap := by
  intro a b hab
  by_cases ha : a = 1
  · subst ha
    by_cases hb : b = 1
    · exact hb.symm
    · rw [unitFixedPrimeDCLMap_one, unitFixedPrimeDCLMap_of_ne_one hb] at hab
      have hge := two_le_coe_nthPrimePNat ((b : ℕ) - 2)
      rw [← hab] at hge
      exact absurd hge (by decide)
  · by_cases hb : b = 1
    · subst hb
      rw [unitFixedPrimeDCLMap_of_ne_one ha, unitFixedPrimeDCLMap_one] at hab
      have hge := two_le_coe_nthPrimePNat ((a : ℕ) - 2)
      rw [hab] at hge
      exact absurd hge (by decide)
    · rw [unitFixedPrimeDCLMap_of_ne_one ha, unitFixedPrimeDCLMap_of_ne_one hb] at hab
      have hidx := nthPrimePNat_injective hab
      have ha2 := two_le_coe_of_ne_one ha
      have hb2 := two_le_coe_of_ne_one hb
      exact PNat.eq (by omega)

/-- `unitFixedPrimeDCLMap` is globally coprime-preserving on `ℕ+`. -/
theorem isCoprimePreserving_unitFixedPrimeDCLMap : IsCoprimePreserving unitFixedPrimeDCLMap := by
  rw [isCoprimePreserving_iff]
  intro a b hab
  by_cases ha : a = 1
  · subst ha; rw [unitFixedPrimeDCLMap_one, ← PNat.coprime_coe]; exact Nat.coprime_one_left _
  · by_cases hb : b = 1
    · subst hb; rw [unitFixedPrimeDCLMap_one, ← PNat.coprime_coe]; exact Nat.coprime_one_right _
    · have hne : a ≠ b := by
        rintro rfl
        exact ha (PNat.eq ((Nat.gcd_self _).symm.trans (PNat.coprime_coe.mpr hab).gcd_eq_one))
      rw [unitFixedPrimeDCLMap_of_ne_one ha, unitFixedPrimeDCLMap_of_ne_one hb,
        coprime_nthPrimePNat_iff]
      intro hidx
      have ha2 := two_le_coe_of_ne_one ha
      have hb2 := two_le_coe_of_ne_one hb
      exact hne (PNat.eq (by omega))

/-- Although `nthPrimeDCLMap` (`x ↦ p_x`) is not coprime-preserving at `(1, 1)`, evolving any
static coprime labeling `f₀` under `nthPrimeDCLMap` produces a valid dynamic coprime labeling
because adjacent vertices in a simple graph are distinct and each time slice is injective. -/
theorem isDynamicCoprimeLabeling_nthPrimeDCLMap {V : Type*} {G : SimpleGraph V} {f₀ : V → ℕ+}
    (hf₀ : G.IsCoprimeLabeling f₀) :
    IsDynamicCoprimeLabeling G nthPrimeDCLMap (evolveLabeling nthPrimeDCLMap f₀) := by
  have hinj : ∀ t : ℕ, Function.Injective (evolveLabeling nthPrimeDCLMap f₀ t) :=
    fun t ↦ (nthPrimeDCLMap_injective.iterate t).comp hf₀.injective
  refine isDynamicCoprimeLabeling_iff.mpr
    ⟨hf₀, hinj, evolveLabeling_succ nthPrimeDCLMap f₀, fun t u v hadj ↦ ?_⟩
  cases t with
  | zero => exact hf₀.coprime hadj
  | succ s =>
    rw [evolveLabeling_succ, Function.comp_apply, Function.comp_apply]
    exact coprime_nthPrimeDCLMap_of_ne ((hinj s).ne (G.ne_of_adj hadj))

/-- For every positive shift `c : ℕ+`, there exist distinct coprime positive integers `a ≠ b` whose
shifted values `a + c` and `b + c` are not coprime (witnessed by `a = 1`, `b = c + 2`). -/
theorem exists_ne_coprime_not_coprime_add (c : ℕ+) :
    ∃ a b : ℕ+, a ≠ b ∧ a.Coprime b ∧ ¬ (a + c).Coprime (b + c) := by
  refine ⟨1, c + 2, fun heq ↦ ?_, PNat.coprime_coe.mp (Nat.coprime_one_left _), ?_⟩
  · have hval : 1 = (c : ℕ) + 2 := congrArg PNat.val heq
    omega
  · rw [← PNat.coprime_coe]
    intro hcop
    have heq1 : (1 + c : ℕ+) = c + 1 := PNat.eq (Nat.add_comm 1 (c : ℕ))
    have heq2 : ((c + 2 + c : ℕ+) : ℕ) = 2 * ((c : ℕ) + 1) := by
      change (c : ℕ) + 2 + (c : ℕ) = 2 * ((c : ℕ) + 1)
      omega
    have hcop' : Nat.Coprime ((c : ℕ) + 1) (2 * ((c : ℕ) + 1)) := by
      simpa [heq1, heq2] using hcop
    have hdvd : (c : ℕ) + 1 ∣ Nat.gcd ((c : ℕ) + 1) (2 * ((c : ℕ) + 1)) :=
      Nat.dvd_gcd dvd_rfl (dvd_mul_left _ _)
    rw [hcop'.gcd_eq_one, Nat.dvd_one] at hdvd
    have hc := c.pos
    omega

/-- No positive additive shift `x ↦ x + c` on `ℕ+` is coprime-preserving. -/
theorem not_isCoprimePreserving_add_right (c : ℕ+) :
    ¬ IsCoprimePreserving (fun x ↦ x + c) := by
  intro hg
  obtain ⟨a, b, _, hab, hnot⟩ := exists_ne_coprime_not_coprime_add c
  exact hnot (hg.coprime hab)

/-! ### 3. Figure 1 and Periodicity vs. Unboundedness (`Tonapi.tex`, Figure 1, Defs 3.3, 3.5) -/

/-- Figure 1 (`Tonapi.tex:115–126`): on `Fin 4`, `pathPrimeLabeling 4` evaluates to
`![1, 2, 3, 4]`. -/
theorem figureOnePathFourValues : pathPrimeLabeling 4 = ![1, 2, 3, 4] := by
  funext i; apply PNat.eq; fin_cases i <;> simp

/-- Figure 1 (`Tonapi.tex:115–126`): `![1, 2, 3, 4]` is a prime labeling of `pathGraph 4`. -/
theorem isPrimeLabeling_figureOne_pathGraph_four : (pathGraph 4).IsPrimeLabeling ![1, 2, 3, 4] :=
  figureOnePathFourValues ▸ isPrimeLabeling_pathPrimeLabeling 4

private lemma mapsTo_iterate_of_bijOn {S : Set ℕ+} {g : ℕ+ → ℕ+} (hbij : Set.BijOn g S S)
    (n : ℕ) : Set.MapsTo (g^[n]) S S := by
  induction n with
  | zero => exact fun _ hx ↦ hx
  | succ n ih => rw [Function.iterate_succ']; exact hbij.mapsTo.comp ih

private lemma injOn_iterate_of_bijOn {S : Set ℕ+} {g : ℕ+ → ℕ+} (hbij : Set.BijOn g S S)
    (n : ℕ) : Set.InjOn (g^[n]) S := by
  induction n with
  | zero => exact fun _ _ _ _ h ↦ h
  | succ n ih =>
    rw [Function.iterate_succ']
    exact hbij.injOn.comp ih (mapsTo_iterate_of_bijOn hbij n)

private lemma exists_pos_iterate_eq_on_finite {S : Set ℕ+} {g : ℕ+ → ℕ+} (hS : S.Finite)
    (hbij : Set.BijOn g S S) : ∃ T : ℕ, 1 ≤ T ∧ ∀ x ∈ S, g^[T] x = x := by
  have : Finite S := hS.to_subtype
  let φ : ℕ → (S → S) := fun n x ↦ ⟨g^[n] x.1, mapsTo_iterate_of_bijOn hbij n x.2⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by omega)
  refine ⟨j - i, by omega, fun x hx ↦ ?_⟩
  have hval : g^[i] x = g^[j] x := congrArg Subtype.val (congrFun hij_eq ⟨x, hx⟩)
  have hj : j = i + (j - i) := by omega
  rw [hj, Function.iterate_add_apply] at hval
  exact (injOn_iterate_of_bijOn hbij i hx (mapsTo_iterate_of_bijOn hbij (j - i) hx) hval).symm

/-- Periodic/bounded DCL criterion: if `S` is a finite set of positive integers containing
`Set.range (f 0)` on which `g` acts as a bijection, then `labelEvolutionSet f ⊆ S`, `f` is a
periodic DCL, and `f` is a bounded DCL (`Tonapi.tex`, Definitions 3.3, 3.5). -/
theorem isPeriodicDCL_of_bijOn_finite {V : Type*} {G : SimpleGraph V} {g : ℕ+ → ℕ+}
    {f : ℕ → V → ℕ+} {S : Set ℕ+} (hf : IsDynamicCoprimeLabeling G g f) (hS : S.Finite)
    (hsub : Set.range (f 0) ⊆ S) (hbij : Set.BijOn g S S) :
    labelEvolutionSet f ⊆ S ∧ IsPeriodicDCL G g f ∧ IsBoundedDCL G g f := by
  have hL_sub : labelEvolutionSet f ⊆ S := by
    rw [labelEvolutionSet_def]
    exact Set.iUnion_subset fun t ↦ by
      rintro _ ⟨v, rfl⟩
      rw [hf.apply_eq_iterate t v]
      exact mapsTo_iterate_of_bijOn hbij t (hsub ⟨v, rfl⟩)
  obtain ⟨T, hT, hfix⟩ := exists_pos_iterate_eq_on_finite hS hbij
  refine ⟨hL_sub, isPeriodicDCL_iff.mpr ⟨hf, T, hT, fun t ↦ funext fun v ↦ ?_⟩,
    isBoundedDCL_iff.mpr ⟨hf, hS.subset hL_sub⟩⟩
  rw [hf.apply_eq_iterate (t + T) v, hf.apply_eq_iterate t v, Function.iterate_add_apply,
    hfix (f 0 v) (hsub ⟨v, rfl⟩)]

/-- Unbounded DCL criterion: if `g` is injective on `ℕ+` and does not act bijectively on any
finite set containing `Set.range (f 0)`, then any dynamic coprime labeling `f` under `g` is
unbounded (`Tonapi.tex`, Definition 3.5). -/
theorem isUnboundedDCL_of_injective_of_not_bijOn_finite {V : Type*} {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} (hf : IsDynamicCoprimeLabeling G g f)
    (hinj : Function.Injective g)
    (hnoperm : ∀ S : Set ℕ+, S.Finite → Set.range (f 0) ⊆ S → ¬ Set.BijOn g S S) :
    IsUnboundedDCL G g f := by
  refine isUnboundedDCL_iff.mpr ⟨hf, fun hfin ↦ ?_⟩
  have : Finite (labelEvolutionSet f) := hfin.to_subtype
  have hmaps : Set.MapsTo g (labelEvolutionSet f) (labelEvolutionSet f) :=
    mapsTo_labelEvolutionSet hf.step
  let gRestrict : labelEvolutionSet f → labelEvolutionSet f := hmaps.restrict g _ _
  have hinj_res : Function.Injective gRestrict := fun x y hxy ↦
    Subtype.ext (hinj (congrArg Subtype.val hxy))
  have hsurj_res : Function.Surjective gRestrict := Finite.injective_iff_surjective.mp hinj_res
  have hsurj : Set.SurjOn g (labelEvolutionSet f) (labelEvolutionSet f) := fun y hy ↦
    let ⟨⟨x, hx⟩, hxy⟩ := hsurj_res ⟨y, hy⟩; ⟨x, hx, congrArg Subtype.val hxy⟩
  exact hnoperm (labelEvolutionSet f) hfin (range_subset_labelEvolutionSet f 0)
    ⟨hmaps, hinj.injOn, hsurj⟩

/-- Non-vacuity witness for `isUnboundedDCL_of_injective_of_not_bijOn_finite`: evolving
`pathPrimeLabeling 2` on `pathGraph 2` under `powerDCLMap 2` yields an unbounded DCL. -/
theorem isUnboundedDCL_evolveLabeling_pathPrimeLabeling_two :
    IsUnboundedDCL (pathGraph 2) (powerDCLMap 2)
      (evolveLabeling (powerDCLMap 2) (pathPrimeLabeling 2)) := by
  have hinj : Function.Injective (powerDCLMap 2) := powerDCLMap_injective (by decide)
  have hdcl := isDynamicCoprimeLabeling_evolveLabeling
    (isPrimeLabeling_pathPrimeLabeling 2).isCoprimeLabeling
    (isCoprimePreserving_powerDCLMap 2) hinj
  refine isUnboundedDCL_of_injective_of_not_bijOn_finite hdcl hinj fun S hS hsub hbij ↦ ?_
  have h2 : (2 : ℕ+) ∈ S := hsub ⟨⟨1, by decide⟩, PNat.eq (by simp)⟩
  have hmono : StrictMono (fun t : ℕ ↦ (2 : ℕ+) ^ (2 ^ t)) := fun a b hab ↦ by
    change (((2 : ℕ+) ^ (2 ^ a) : ℕ+) : ℕ) < (((2 : ℕ+) ^ (2 ^ b) : ℕ+) : ℕ)
    rw [PNat.pow_coe, PNat.pow_coe]
    exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hab)
  have hrange : Set.range (fun t : ℕ ↦ (2 : ℕ+) ^ (2 ^ t)) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    simpa [powerDCLMap_iterate] using mapsTo_iterate_of_bijOn hbij t h2
  exact (Set.infinite_range_of_injective hmono.injective) (hS.subset hrange)

/-- In an unbounded dynamic coprime labeling, vertex labels exceed every natural-number bound `M`
at some time step and vertex. -/
theorem IsUnboundedDCL.exists_gt {V : Type*} {G : SimpleGraph V} {g : ℕ+ → ℕ+}
    {f : ℕ → V → ℕ+} (hf : IsUnboundedDCL G g f) (M : ℕ) :
    ∃ (t : ℕ) (v : V), M < (f t v : ℕ) := by
  by_contra! hle
  have hsub : labelEvolutionSet f ⊆ PNat.val ⁻¹' Set.Iic M := fun x hx ↦
    let ⟨t, v, htv⟩ := mem_labelEvolutionSet_iff.mp hx; htv ▸ hle t v
  exact hf.infinite_labelEvolutionSet
    (((Set.finite_Iic M).preimage PNat.coe_injective.injOn).subset hsub)

/-- On a finite vertex type, a dynamic coprime labeling `f` with respect to `g` is periodic if and
only if its label-evolution set `labelEvolutionSet f` is finite and `g` acts bijectively on
`labelEvolutionSet f` (`Tonapi.tex`, Definition 3.3). -/
theorem isPeriodicDCL_iff_finite_and_bijOn {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} :
    IsPeriodicDCL G g f ↔
      IsDynamicCoprimeLabeling G g f ∧ (labelEvolutionSet f).Finite ∧
        Set.BijOn g (labelEvolutionSet f) (labelEvolutionSet f) := by
  refine ⟨fun hperDCL ↦ ?_, fun ⟨hf, hfin, hbij⟩ ↦
    (isPeriodicDCL_of_bijOn_finite hf hfin (range_subset_labelEvolutionSet f 0) hbij).2.1⟩
  obtain ⟨hf, T, hT, hper⟩ := isPeriodicDCL_iff.mp hperDCL
  have hadd_mul : ∀ r q : ℕ, f (r + q * T) = f r := by
    intro r q
    induction q with
    | zero => simp
    | succ q ih => rw [show r + (q + 1) * T = (r + q * T) + T by ring, hper, ih]
  have hmod : ∀ t : ℕ, f t = f (t % T) := fun t ↦ by
    conv_lhs => rw [← Nat.mod_add_div t T, mul_comm T (t / T)]
    exact hadd_mul (t % T) (t / T)
  have hT_pos : 0 < T := by omega
  have hsub_fin : labelEvolutionSet f ⊆ ⋃ i : Fin T, Set.range (f i.val) := by
    intro x hx
    obtain ⟨t, v, rfl⟩ := mem_labelEvolutionSet_iff.mp hx
    rw [hmod t]
    exact Set.mem_iUnion.mpr ⟨⟨t % T, Nat.mod_lt t hT_pos⟩, v, rfl⟩
  have hfin : (labelEvolutionSet f).Finite :=
    (Set.finite_iUnion fun i : Fin T ↦ Set.finite_range (f i.val)).subset hsub_fin
  have hmaps := mapsTo_labelEvolutionSet hf.step
  have hsurj : Set.SurjOn g (labelEvolutionSet f) (labelEvolutionSet f) := by
    intro y hy
    obtain ⟨t, v, rfl⟩ := mem_labelEvolutionSet_iff.mp hy
    refine ⟨f (t + (T - 1)) v, mem_labelEvolutionSet_iff.mpr ⟨t + (T - 1), v, rfl⟩, ?_⟩
    have hstep_eval := congrFun (hf.step (t + (T - 1))) v
    rw [show t + (T - 1) + 1 = t + T by omega, hper t] at hstep_eval
    exact hstep_eval.symm
  have : Finite (labelEvolutionSet f) := hfin.to_subtype
  let gRestrict : labelEvolutionSet f → labelEvolutionSet f := hmaps.restrict g _ _
  have hsurj_res : Function.Surjective gRestrict := fun ⟨y, hy⟩ ↦
    let ⟨x, hx, hxy⟩ := hsurj hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hinj_res : Function.Injective gRestrict := Finite.injective_iff_surjective.mpr hsurj_res
  have hinj : Set.InjOn g (labelEvolutionSet f) := fun x hx y hy hxy ↦
    congrArg Subtype.val (hinj_res (show gRestrict ⟨x, hx⟩ = gRestrict ⟨y, hy⟩ from
      Subtype.ext hxy))
  exact ⟨hf, hfin, hmaps, hinj, hsurj⟩

/-- Every periodic dynamic coprime labeling on a finite vertex type is bounded. -/
theorem IsPeriodicDCL.isBoundedDCL {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} (hf : IsPeriodicDCL G g f) : IsBoundedDCL G g f :=
  let ⟨hdcl, hfin, _⟩ := isPeriodicDCL_iff_finite_and_bijOn.mp hf
  isBoundedDCL_iff.mpr ⟨hdcl, hfin⟩

/-! ### 4. Existence Equivalence and Power Dynamics -/

/-- Theorem 4.1: a simple graph `G` admits a dynamic coprime
labeling with respect to some coprime-preserving map `g` iff `G` admits a static coprime
labeling. -/
theorem exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling {V : Type*}
    {G : SimpleGraph V} :
    (∃ g f, IsCoprimePreserving g ∧ IsDynamicCoprimeLabeling G g f) ↔
      ∃ f₀, G.IsCoprimeLabeling f₀ :=
  ⟨fun ⟨_, f, _, hf⟩ ↦ ⟨f 0, hf.isCoprimeLabeling_zero⟩, fun ⟨f₀, hf₀⟩ ↦
    ⟨powerDCLMap 2, evolveLabeling (powerDCLMap 2) f₀,
      isCoprimePreserving_powerDCLMap 2,
      isDynamicCoprimeLabeling_evolveLabeling hf₀ (isCoprimePreserving_powerDCLMap 2)
        (powerDCLMap_injective (by decide))⟩⟩

/-- A simple graph `G` admits a dynamic coprime labeling under an arbitrary transformation `g` if
and only if `G` admits a static coprime labeling. -/
theorem exists_isDynamicCoprimeLabeling_unrestricted_iff_exists_isCoprimeLabeling {V : Type*}
    {G : SimpleGraph V} :
    (∃ g f, IsDynamicCoprimeLabeling G g f) ↔ ∃ f₀, G.IsCoprimeLabeling f₀ :=
  ⟨fun ⟨_, f, hf⟩ ↦ ⟨f 0, hf.isCoprimeLabeling_zero⟩, fun h ↦
    let ⟨g, f, _, hf⟩ := exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling.mpr h
    ⟨g, f, hf⟩⟩

/-- On a finite vertex type, `G` admits a dynamic coprime labeling with respect to some
coprime-preserving map `g` if and only if `G` admits a `k`-bounded static coprime labeling for some
`k : ℕ`. -/
theorem exists_isDynamicCoprimeLabeling_iff_exists_isBoundedCoprimeLabeling {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∃ g f, IsCoprimePreserving g ∧ IsDynamicCoprimeLabeling G g f) ↔
      ∃ k f₀, G.IsBoundedCoprimeLabeling k f₀ :=
  exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling.trans
    exists_isBoundedCoprimeLabeling_iff_exists_isCoprimeLabeling.symm

/-- Every simple graph on a finite vertex type admits a dynamic coprime labeling with respect to a
coprime-preserving transformation. -/
theorem exists_isDynamicCoprimeLabeling_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ g f, IsCoprimePreserving g ∧ IsDynamicCoprimeLabeling G g f :=
  exists_isDynamicCoprimeLabeling_iff_exists_isCoprimeLabeling.mpr (exists_isCoprimeLabeling G)

/-- Lemma 4.9: evolving any static coprime labeling `f₀` under
`powerDCLMap k` (`x ↦ x ^ k`) with `1 ≤ k` yields `(f₀ v) ^ (k ^ t)`, preserves edge coprimality
at all times, and defines a dynamic coprime labeling of `G`. -/
theorem isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap {V : Type*} {G : SimpleGraph V}
    {f₀ : V → ℕ+} {k : ℕ} (hf₀ : G.IsCoprimeLabeling f₀) (hk : 1 ≤ k) :
    (∀ t v, evolveLabeling (powerDCLMap k) f₀ t v = (f₀ v) ^ (k ^ t)) ∧
      (∀ (t : ℕ) ⦃u v : V⦄, G.Adj u v →
        (evolveLabeling (powerDCLMap k) f₀ t u).Coprime
          (evolveLabeling (powerDCLMap k) f₀ t v)) ∧
      IsDynamicCoprimeLabeling G (powerDCLMap k) (evolveLabeling (powerDCLMap k) f₀) := by
  have hdcl := isDynamicCoprimeLabeling_evolveLabeling hf₀ (isCoprimePreserving_powerDCLMap k)
    (powerDCLMap_injective hk)
  exact ⟨fun t v ↦ powerDCLMap_iterate k t (f₀ v), hdcl.coprime, hdcl⟩

/-- Remark 4.10 (`Tonapi.tex:360–364`): at exponent `k = 1`, evolving a static coprime labeling
`f₀` under `powerDCLMap 1` gives a stationary (period-`1`) periodic dynamic coprime labeling. -/
theorem isPeriodicDCL_evolveLabeling_powerDCLMap_one {V : Type*} {G : SimpleGraph V}
    {f₀ : V → ℕ+} (hf₀ : G.IsCoprimeLabeling f₀) :
    IsPeriodicDCL G (powerDCLMap 1) (evolveLabeling (powerDCLMap 1) f₀) := by
  obtain ⟨heval, _, hdcl⟩ := isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap hf₀ le_rfl
  refine isPeriodicDCL_iff.mpr ⟨hdcl, 1, le_rfl, fun t ↦ funext fun v ↦ ?_⟩
  rw [heval (t + 1) v, heval t v, one_pow, one_pow]

/-- Remark 4.10 (`Tonapi.tex:360–364`): for `2 ≤ k`, evolving a static coprime labeling `f₀` under
`powerDCLMap k` yields an unbounded dynamic coprime labeling whenever some vertex carries an
initial label at least `2`. -/
theorem isUnboundedDCL_evolveLabeling_powerDCLMap {V : Type*} {G : SimpleGraph V}
    {f₀ : V → ℕ+} {k : ℕ} (hf₀ : G.IsCoprimeLabeling f₀) (hk : 2 ≤ k)
    (hv : ∃ v : V, 2 ≤ (f₀ v : ℕ)) :
    IsUnboundedDCL G (powerDCLMap k) (evolveLabeling (powerDCLMap k) f₀) := by
  obtain ⟨heval, _, hdcl⟩ :=
    isDynamicCoprimeLabeling_evolveLabeling_powerDCLMap hf₀ (by omega : 1 ≤ k)
  obtain ⟨v, _⟩ := hv
  let φ : ℕ → ℕ+ := fun t ↦ evolveLabeling (powerDCLMap k) f₀ t v
  have hφ_strict : StrictMono φ := fun t₁ t₂ ht ↦ by
    dsimp only [φ]
    change ((evolveLabeling (powerDCLMap k) f₀ t₁ v : ℕ+) : ℕ) <
      ((evolveLabeling (powerDCLMap k) f₀ t₂ v : ℕ+) : ℕ)
    rw [heval t₁ v, heval t₂ v, PNat.pow_coe, PNat.pow_coe]
    exact Nat.pow_lt_pow_right (by omega : 1 < (f₀ v : ℕ))
      (Nat.pow_lt_pow_right (by omega : 1 < k) ht)
  have hsub : Set.range φ ⊆ labelEvolutionSet (evolveLabeling (powerDCLMap k) f₀) := by
    rintro _ ⟨t, rfl⟩; exact mem_labelEvolutionSet_iff.mpr ⟨t, v, rfl⟩
  exact isUnboundedDCL_iff.mpr
    ⟨hdcl, (Set.infinite_range_of_injective hφ_strict.injective).mono hsub⟩

/-- On any graph with at least two vertices (`[Nontrivial V]`), evolving a static coprime labeling
`f₀` under `powerDCLMap k` for `2 ≤ k` is unconditionally unbounded. -/
theorem isUnboundedDCL_evolveLabeling_powerDCLMap_of_nontrivial {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} {f₀ : V → ℕ+} {k : ℕ} (hf₀ : G.IsCoprimeLabeling f₀) (hk : 2 ≤ k) :
    IsUnboundedDCL G (powerDCLMap k) (evolveLabeling (powerDCLMap k) f₀) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne : f₀ u ≠ f₀ v := hf₀.injective.ne huv
  have hex : ∃ w : V, 2 ≤ (f₀ w : ℕ) := by
    by_cases hu : f₀ u = 1
    · exact ⟨v, two_le_coe_of_ne_one fun hv1 ↦ hne (hu.trans hv1.symm)⟩
    · exact ⟨u, two_le_coe_of_ne_one hu⟩
  exact isUnboundedDCL_evolveLabeling_powerDCLMap hf₀ hk hex

/-! ### 5. Edge-Coprimality Verification (`Tonapi.tex`, Remark 5.2) -/

/-- `PreservesEdgeCoprimality G g f₀` holds if and only if there is no time step `t` and adjacent
pair `u, v` where coprimality fails (`Tonapi.tex`, Remark 5.2). -/
theorem preservesEdgeCoprimality_iff_not_exists_failure {V : Type*} {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f₀ : V → ℕ+} :
    PreservesEdgeCoprimality G g f₀ ↔
      ¬ ∃ (t : ℕ) (u v : V), G.Adj u v ∧
        ¬ (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v) := by
  simp [preservesEdgeCoprimality_iff]

/-- Every dynamic coprime labeling `f` witnesses `PreservesEdgeCoprimality G g (f 0)`. -/
theorem IsDynamicCoprimeLabeling.preservesEdgeCoprimality {V : Type*} {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} (hf : IsDynamicCoprimeLabeling G g f) :
    PreservesEdgeCoprimality G g (f 0) := by
  rw [preservesEdgeCoprimality_iff]
  intro t u v hadj
  rw [← hf.eq_evolveLabeling]
  exact hf.coprime t hadj

/-- Every dynamic coprime labeling `f` witnesses `AdmitsEdgeCoprimeEvolution G g`. -/
theorem IsDynamicCoprimeLabeling.admitsEdgeCoprimeEvolution {V : Type*} {G : SimpleGraph V}
    {g : ℕ+ → ℕ+} {f : ℕ → V → ℕ+} (hf : IsDynamicCoprimeLabeling G g f) :
    AdmitsEdgeCoprimeEvolution G g :=
  admitsEdgeCoprimeEvolution_iff.mpr
    ⟨f 0, hf.isCoprimeLabeling_zero, hf.preservesEdgeCoprimality⟩

/-- Bounded-horizon edge-coprimality verification up to time `T` is decidable on any finite graph
with decidable adjacency (`Tonapi.tex`, Remark 5.2). -/
scoped instance instDecidableBoundedEdgeCoprimality {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (g : ℕ+ → ℕ+) (f₀ : V → ℕ+) (T : ℕ) :
    Decidable (∀ t < T, ∀ u v : V, G.Adj u v →
      (evolveLabeling g f₀ t u).Coprime (evolveLabeling g f₀ t v)) :=
  decidable_of_iff
    (∀ t : Fin T, ∀ u v : V, G.Adj u v →
      Nat.Coprime (evolveLabeling g f₀ t.val u : ℕ) (evolveLabeling g f₀ t.val v : ℕ))
    ⟨fun h t ht u v hadj ↦ PNat.coprime_coe.mp (h ⟨t, ht⟩ u v hadj),
      fun h t u v hadj ↦ PNat.coprime_coe.mpr (h t.val t.isLt u v hadj)⟩

end Papers.arxiv_2603_22552
