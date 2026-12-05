module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21829.Elementary
public import PaperLib.Analysis.Analytic.GermRing
public import PaperLib.Analysis.Meromorphic.GermValuation
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import TauCeti.RingTheory.HahnSeries.Derivation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergent Hahn Germs, Real Hahn OADEs, and Tropical Painlevé Applications

This module formalizes §5.1 and §5.5 of the paper (`GLV.tex:864-904, 1063, 1399-1516`):
- The commutative diagram (`diag:relevant`) relating complex-analytic germs `𝒪_{ℂ,0}`,
  meromorphic germs `ℳ_{ℂ,0}`, convergent Hahn germs `ℋ_{ℂ,0}`, formal power/Laurent/Hahn series
  `ℂ⟦t^ℕ⟧ ↪ ℂ⟦t^ℤ⟧ ↪ ℂ⟦t^ℝ⟧`, their Boolean tropicalizations `𝔹⟦t^Γ⟧`, and orders `ord_t`;
- The real Hahn derivation `realHahnDeriv` (`d/dt` on `HahnSeries ℝ ℂ`), differential monomial
  evaluations `evalRealHahnMonomial`, ordinary algebraic differential equations `OADE` (`𝔓`),
  solution order sets `oadeOrders` (`S(𝔓, 0)`) and `nondegOadeOrders`, and tropicalization
  `tropOADE` (`trop(𝔓)`);
- The repaired tropical Hahn theorem (`prop:trop_Hahn`), main tropical Painlevé factorization
  (`thm:app_tropical_Painleve`, `diag:factorization`), `CoherentOrderProperty` (`Prop L1467`,
  `diag:factorization:2`), and Grigoriev's counterexample (`ex_Grigoriev`, `tab:placeholder`).

## Main declarations

- `intToRealHahn`, `natToIntHahn`, `natToRealHahn`, `IsConvergentHahn`,
  `convergentHahnSubalgebra`, `convergentHahnInclusion`, `meromorphicToConvergentHahn`
- `intToRealHahn_comp_ofPowerSeries`, `laurentSeries_toMeromorphicGerms`,
  `suppMap_ofPowerSeries_nat`, `suppMap_ofPowerSeries_int`, `suppMap_intToRealHahn`,
  `laurent_regular_or_pole`
- `realHahnDeriv`, `coeff_realHahnDeriv`, `suppMap_realHahnDeriv`,
  `suppMap_iterate_realHahnDeriv`, `evalRealHahnMonomial`, `orderTop_evalRealHahnMonomial`
- `OADE`, `evalOADE`, `hahnAlgSolSet`, `oadeOrders`, `nondegOadeOrders`, `tropOADE`
- `isTropVanishing_suppMap_of_mem_hahnAlgSolSet`, `suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet`,
  `suppMap_mem_hahnSolSet_of_minOrder_eq_zero`, `nondegOadeOrders_subset_elemSolSet_orders`,
  `oadeOrders_subset_elemSolSet_orders_of_minOrder_eq_zero`
- `CoherentOrderProperty`, `coherentMinMap`,
  `nondegOadeOrders_subset_minSolSet_orders_of_coherent`,
  `oadeOrders_subset_minSolSet_orders_of_coherent`
- `grigorievSupport`, `grigorievP`, `grigoriev_table_monomials`, `grigoriev_minimal_sols`,
  `grigoriev_elem_not_minimal_not_coherent`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries Filter Topology

/-! ### 1. Complex-analytic, meromorphic, and convergent Hahn germs (`diag:relevant`) -/

section AnalyticToConvergentHahn

private lemma boolHahn_ext_support' {Γ : Type*} [PartialOrder Γ]
    {φ ψ : HahnSeries Γ BoolSemifield} (h : φ.support = ψ.support) : φ = ψ := by
  ext g
  have hiff : g ∈ φ.support ↔ g ∈ ψ.support := by rw [h]
  rw [mem_support, mem_support] at hiff
  rcases BoolSemifield.eq_zero_or_eq_one (φ.coeff g) with h1 | h1 <;>
    rcases BoolSemifield.eq_zero_or_eq_one (ψ.coeff g) with h2 | h2
  · rw [h1, h2]
  · exfalso; simp [h1, h2] at hiff
  · exfalso; simp [h1, h2] at hiff
  · rw [h1, h2]

/-- Canonical embedding of formal Laurent series `ℂ⸨t⸩` into real-exponent Hahn series
`ℂ⟦t^ℝ⟧`. -/
noncomputable def intToRealHahn : LaurentSeries ℂ →+* HahnSeries ℝ ℂ :=
  HahnSeries.embDomainRingHom (Int.castRingHom ℝ).toAddMonoidHom Int.cast_injective
    fun _ _ ↦ Int.cast_le

/-- Definitional formula for `intToRealHahn`. -/
theorem intToRealHahn_def :
    intToRealHahn =
      HahnSeries.embDomainRingHom (Int.castRingHom ℝ).toAddMonoidHom Int.cast_injective
        fun _ _ ↦ Int.cast_le := by rfl

/-- Canonical embedding of formal power series `ℂ⟦t⟧` into formal Laurent series `ℂ⸨t⸩`. -/
noncomputable def natToIntHahn : PowerSeries ℂ →+* LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ

/-- Definitional formula for `natToIntHahn`. -/
theorem natToIntHahn_def : natToIntHahn = HahnSeries.ofPowerSeries ℤ ℂ := by rfl

/-- Canonical embedding of formal power series `ℂ⟦t⟧` into real-exponent Hahn series
`ℂ⟦t^ℝ⟧`. -/
noncomputable def natToRealHahn : PowerSeries ℂ →+* HahnSeries ℝ ℂ :=
  HahnSeries.ofPowerSeries ℝ ℂ

/-- Definitional formula for `natToRealHahn`. -/
theorem natToRealHahn_def : natToRealHahn = HahnSeries.ofPowerSeries ℝ ℂ := by rfl

@[simp]
theorem coeff_intToRealHahn_intCast (x : LaurentSeries ℂ) (z : ℤ) :
    (intToRealHahn x).coeff (z : ℝ) = x.coeff z := by
  rw [intToRealHahn_def, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_coeff

theorem coeff_intToRealHahn_of_notMem_range (x : LaurentSeries ℂ) {r : ℝ}
    (hr : r ∉ Set.range (Int.cast : ℤ → ℝ)) : (intToRealHahn x).coeff r = 0 := by
  rw [intToRealHahn_def, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.embDomain_of_notMem_range hr

@[simp]
theorem intToRealHahn_single (z : ℤ) (c : ℂ) :
    intToRealHahn (single z c) = single (z : ℝ) c := by
  rw [intToRealHahn_def, HahnSeries.embDomainRingHom_apply, HahnSeries.embDomain_single]
  rfl

theorem intToRealHahn_injective : Function.Injective intToRealHahn := by
  intro x y hxy; ext z
  simpa using congrArg (fun s : HahnSeries ℝ ℂ ↦ s.coeff (z : ℝ)) hxy

theorem intToRealHahn_eq_zero_iff {x : LaurentSeries ℂ} : intToRealHahn x = 0 ↔ x = 0 :=
  ⟨fun h ↦ intToRealHahn_injective (h.trans intToRealHahn.map_zero.symm),
   fun h ↦ h ▸ intToRealHahn.map_zero⟩

/-- Order preservation along `intToRealHahn : ℂ⸨t⸩ →+* ℂ⟦t^ℝ⟧`. -/
@[simp]
theorem orderTop_intToRealHahn (x : LaurentSeries ℂ) :
    (intToRealHahn x).orderTop = WithTop.map Int.cast x.orderTop := by
  rw [intToRealHahn_def, HahnSeries.embDomainRingHom_apply]
  exact HahnSeries.orderTop_embDomain

/-- Triangle `ℂ⟦t⟧ → ℂ⸨t⸩ → ℂ⟦t^ℝ⟧` in `diag:relevant` commutes. -/
theorem intToRealHahn_comp_ofPowerSeries (f : PowerSeries ℂ) :
    intToRealHahn (HahnSeries.ofPowerSeries ℤ ℂ f) = HahnSeries.ofPowerSeries ℝ ℂ f := by
  ext r
  by_cases hr : ∃ n : ℕ, (n : ℝ) = r
  · rcases hr with ⟨n, rfl⟩
    have hcoe : ((n : ℤ) : ℝ) = (n : ℝ) := by simp
    rw [← hcoe, coeff_intToRealHahn_intCast, HahnSeries.ofPowerSeries_apply_coeff, hcoe,
      HahnSeries.ofPowerSeries_apply_coeff]
  · have hr' : r ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℝ) := fun ⟨n, hn⟩ ↦ hr ⟨n, hn⟩
    conv_rhs => rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range hr']
    by_cases hrz : ∃ z : ℤ, (z : ℝ) = r
    · rcases hrz with ⟨z, rfl⟩
      rw [coeff_intToRealHahn_intCast, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩
      exact hr ⟨n, by simpa using congrArg (Int.cast : ℤ → ℝ) hn⟩
    · exact coeff_intToRealHahn_of_notMem_range _ fun ⟨z, hz⟩ ↦ hrz ⟨z, hz⟩

theorem intToRealHahn_natToIntHahn (f : PowerSeries ℂ) :
    intToRealHahn (natToIntHahn f) = natToRealHahn f :=
  intToRealHahn_comp_ofPowerSeries f

@[simp]
theorem coeff_natToIntHahn (f : PowerSeries ℂ) (n : ℕ) :
    (natToIntHahn f).coeff (n : ℤ) = PowerSeries.coeff n f := by
  rw [natToIntHahn_def, HahnSeries.ofPowerSeries_apply_coeff]

@[simp]
theorem coeff_natToRealHahn (f : PowerSeries ℂ) (n : ℕ) :
    (natToRealHahn f).coeff (n : ℝ) = PowerSeries.coeff n f := by
  rw [natToRealHahn_def, HahnSeries.ofPowerSeries_apply_coeff]

/-- `intToRealHahn` promoted to a `ℂ`-algebra homomorphism. -/
noncomputable def intToRealHahnAlgHom : LaurentSeries ℂ →ₐ[ℂ] HahnSeries ℝ ℂ :=
  { intToRealHahn with
    commutes' := fun c ↦ by
      change intToRealHahn (algebraMap ℂ (LaurentSeries ℂ) c) =
        algebraMap ℂ (HahnSeries ℝ ℂ) c
      rw [LaurentSeries.algebraMap_apply, HahnSeries.algebraMap_apply',
        PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
        intToRealHahn_single, Int.cast_zero, HahnSeries.C_apply] }

theorem intToRealHahnAlgHom_def (x : LaurentSeries ℂ) :
    intToRealHahnAlgHom x = intToRealHahn x := by rfl

@[simp]
theorem intToRealHahnAlgHom_apply (x : LaurentSeries ℂ) :
    intToRealHahnAlgHom x = intToRealHahn x := by rfl

/-- A real Hahn series `Φ ∈ ℂ⟦t^ℝ⟧` is **convergent** near `0` if `∑_g ‖Φ.coeff g‖ * r ^ g`
converges for some `r > 0` (`GLV.tex:1063`, `ℋ_{ℂ,0}`). -/
def IsConvergentHahn (Φ : HahnSeries ℝ ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun g : ℝ ↦ ‖Φ.coeff g‖ * r ^ g)

theorem isConvergentHahn_iff {Φ : HahnSeries ℝ ℂ} :
    IsConvergentHahn Φ ↔ ∃ r : ℝ, 0 < r ∧ Summable (fun g : ℝ ↦ ‖Φ.coeff g‖ * r ^ g) :=
  Iff.rfl

/-- Monotonicity of convergence radius for real Hahn series: convergence at `r` implies
convergence at every `0 < s ≤ r`. -/
theorem isConvergentHahn_mono {Φ : HahnSeries ℝ ℂ} {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : Summable (fun g : ℝ ↦ ‖Φ.coeff g‖ * r ^ g)) :
    Summable (fun g : ℝ ↦ ‖Φ.coeff g‖ * s ^ g) := by
  by_cases hΦ : Φ = 0
  · subst hΦ; simp [summable_zero]
  have hpos_r : 0 < r := hs.trans_le hsr
  have hsr_pos : 0 < s / r := div_pos hs hpos_r
  have hsr_le : s / r ≤ 1 := (div_le_one hpos_r).mpr hsr
  refine Summable.of_nonneg_of_le
    (fun g ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hs.le g)) (fun g ↦ ?_)
    (hr.mul_left ((s / r) ^ Φ.order))
  by_cases hg : Φ.coeff g = 0
  · simp [hg]
  have hrpow_le : (s / r) ^ g ≤ (s / r) ^ Φ.order :=
    Real.rpow_le_rpow_of_exponent_ge hsr_pos hsr_le (HahnSeries.order_le_of_coeff_ne_zero hg)
  have hs_eq : s ^ g = (s / r) ^ g * r ^ g := by
    rw [← Real.mul_rpow hsr_pos.le hpos_r.le, div_mul_cancel₀ _ hpos_r.ne']
  rw [hs_eq]
  calc ‖Φ.coeff g‖ * ((s / r) ^ g * r ^ g)
      = (s / r) ^ g * (‖Φ.coeff g‖ * r ^ g) := by ring
    _ ≤ (s / r) ^ Φ.order * (‖Φ.coeff g‖ * r ^ g) := by gcongr

theorem isConvergentHahn_zero : IsConvergentHahn 0 := ⟨1, one_pos, by simp [summable_zero]⟩

theorem isConvergentHahn_single (g₀ : ℝ) (c : ℂ) : IsConvergentHahn (single g₀ c) := by
  refine ⟨1, one_pos, summable_of_ne_finset_zero (s := {g₀}) fun g hg ↦ ?_⟩
  simp [HahnSeries.coeff_single_of_ne (by simpa using hg)]

theorem isConvergentHahn_add {Φ Ψ : HahnSeries ℝ ℂ} (hΦ : IsConvergentHahn Φ)
    (hΨ : IsConvergentHahn Ψ) : IsConvergentHahn (Φ + Ψ) := by
  rcases hΦ with ⟨r₁, hr₁, hs₁⟩; rcases hΨ with ⟨r₂, hr₂, hs₂⟩
  let r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  refine ⟨r, hr, Summable.of_nonneg_of_le
    (fun g ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.le g)) (fun g ↦ ?_)
    ((isConvergentHahn_mono hr (min_le_left _ _) hs₁).add
      (isConvergentHahn_mono hr (min_le_right _ _) hs₂))⟩
  rw [HahnSeries.coeff_add]
  calc ‖Φ.coeff g + Ψ.coeff g‖ * r ^ g
      ≤ (‖Φ.coeff g‖ + ‖Ψ.coeff g‖) * r ^ g :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg hr.le g)
    _ = ‖Φ.coeff g‖ * r ^ g + ‖Ψ.coeff g‖ * r ^ g := add_mul _ _ _

theorem isConvergentHahn_mul {Φ Ψ : HahnSeries ℝ ℂ} (hΦ : IsConvergentHahn Φ)
    (hΨ : IsConvergentHahn Ψ) : IsConvergentHahn (Φ * Ψ) := by
  classical
  rcases hΦ with ⟨r₁, hr₁, hs₁⟩; rcases hΨ with ⟨r₂, hr₂, hs₂⟩
  let r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  let F : ℝ × ℝ → ℝ := fun p ↦ (‖Φ.coeff p.1‖ * r ^ p.1) * (‖Ψ.coeff p.2‖ * r ^ p.2)
  have hnn : ∀ g : ℝ, 0 ≤ ‖Φ.coeff g‖ * r ^ g :=
    fun g ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.le g)
  have hF_nonneg : 0 ≤ F := fun p ↦ mul_nonneg (hnn p.1)
    (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.le p.2))
  have hF_sum : Summable F :=
    (isConvergentHahn_mono hr (min_le_left _ _) hs₁).mul_of_nonneg
      (isConvergentHahn_mono hr (min_le_right _ _) hs₂) hnn
      fun b ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.le b)
  refine ⟨r, hr, summable_of_sum_le (c := ∑' ij : ℝ × ℝ, F ij)
    (fun g ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hr.le g)) fun s ↦ ?_⟩
  have hterm : ∀ g : ℝ, ‖(Φ * Ψ).coeff g‖ * r ^ g ≤
      ∑ ij ∈ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g, F ij := fun g ↦ by
    rw [HahnSeries.coeff_mul]
    calc ‖∑ ij ∈ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g,
            Φ.coeff ij.1 * Ψ.coeff ij.2‖ * r ^ g
        ≤ ∑ ij ∈ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g,
            ‖Φ.coeff ij.1 * Ψ.coeff ij.2‖ * r ^ g := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.rpow_nonneg hr.le g)
      _ = ∑ ij ∈ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g, F ij :=
          Finset.sum_congr rfl fun ij hij ↦ by
            have hsum : ij.1 + ij.2 = g := (Finset.mem_antidiagonal.mp hij).2.2
            rw [norm_mul, ← hsum, Real.rpow_add hr]; simp only [F]; ring
  have hdisj : Set.Pairwise (s : Set ℝ) fun g₁ g₂ ↦
      Disjoint (Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g₁)
        (Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g₂) := by
    intro g₁ _ g₂ _ hne; rw [Finset.disjoint_left]; intro ij h1 h2
    exact hne ((Finset.mem_antidiagonal.mp h1).2.2.symm.trans
      (Finset.mem_antidiagonal.mp h2).2.2)
  calc ∑ g ∈ s, ‖(Φ * Ψ).coeff g‖ * r ^ g
      ≤ ∑ g ∈ s, ∑ ij ∈ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g, F ij :=
        Finset.sum_le_sum fun g _ ↦ hterm g
    _ = ∑ ij ∈ s.biUnion fun g ↦ Finset.antidiagonal Φ.isPWO_support Ψ.isPWO_support g, F ij :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑' ij : ℝ × ℝ, F ij := hF_sum.sum_le_tsum _ fun ij _ ↦ hF_nonneg ij

/-- The `ℂ`-subalgebra `ℋ_{ℂ,0} ⊂ ℂ⟦t^ℝ⟧` of convergent Hahn germs near `0`
(`GLV.tex:1063`). -/
noncomputable def convergentHahnSubalgebra : Subalgebra ℂ (HahnSeries ℝ ℂ) where
  carrier := { Φ | IsConvergentHahn Φ }
  mul_mem' hΦ hΨ := isConvergentHahn_mul hΦ hΨ
  one_mem' := by
    change IsConvergentHahn (1 : HahnSeries ℝ ℂ)
    rw [← single_zero_one]; exact isConvergentHahn_single 0 1
  add_mem' hΦ hΨ := isConvergentHahn_add hΦ hΨ
  zero_mem' := isConvergentHahn_zero
  algebraMap_mem' c := by
    change IsConvergentHahn (algebraMap ℂ (HahnSeries ℝ ℂ) c)
    rw [algebraMap_apply', PowerSeries.algebraMap_eq, ofPowerSeries_C, C_apply]
    exact isConvergentHahn_single 0 c

theorem convergentHahnSubalgebra_def :
    (convergentHahnSubalgebra : Set (HahnSeries ℝ ℂ)) = { Φ | IsConvergentHahn Φ } := by rfl

@[simp]
theorem mem_convergentHahnSubalgebra_iff {Φ : HahnSeries ℝ ℂ} :
    Φ ∈ convergentHahnSubalgebra ↔ IsConvergentHahn Φ := Iff.rfl

/-- Canonical inclusion `ℋ_{ℂ,0} →ₐ[ℂ] ℂ⟦t^ℝ⟧` (`diag:relevant`). -/
noncomputable def convergentHahnInclusion :
    convergentHahnSubalgebra →ₐ[ℂ] HahnSeries ℝ ℂ := convergentHahnSubalgebra.val

theorem convergentHahnInclusion_def :
    convergentHahnInclusion = convergentHahnSubalgebra.val := by rfl

@[simp]
theorem convergentHahnInclusion_apply (Φ : convergentHahnSubalgebra) :
    convergentHahnInclusion Φ = Φ.1 := by rfl

private lemma isConvergentHahn_ofPowerSeries_of_analyticAt {h : ℂ → ℂ}
    (hh : AnalyticAt ℂ h 0) :
    IsConvergentHahn (HahnSeries.ofPowerSeries ℝ ℂ (TauCeti.taylorSeries h 0)) := by
  obtain ⟨p, R, hp⟩ := hh
  have hp_pos : 0 < p.radius := hp.r_pos.trans_le hp.r_le
  have hex_r : ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < p.radius := by
    by_cases htop : p.radius = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · refine ⟨p.radius.toNNReal / 2, half_pos (ENNReal.toNNReal_pos hp_pos.ne' htop), ?_⟩
      calc ((p.radius.toNNReal / 2 : NNReal) : ENNReal)
          < (p.radius.toNNReal : ENNReal) := ENNReal.coe_lt_coe.mpr
            (half_lt_self (ENNReal.toNNReal_pos hp_pos.ne' htop))
        _ = p.radius := ENNReal.coe_toNNReal htop
  rcases hex_r with ⟨r, hr_pos, hr_lt⟩
  have hsum_coeff :
      Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (TauCeti.taylorSeries h 0)‖ * (r : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n)) (fun n ↦ ?_)
      (p.summable_norm_mul_pow hr_lt)
    rw [hp.hasFPowerSeriesAt.coeff_taylorSeries n]
    have hcoeff_eq : p.coeff n = (p n) (fun _ ↦ (1 : ℂ)) := by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]; simp
    have hle_norm : ‖p.coeff n‖ ≤ ‖p n‖ := by
      rw [hcoeff_eq]
      have hle := ContinuousMultilinearMap.le_opNorm (p n) (fun _ : Fin n ↦ (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at hle; exact hle
    exact mul_le_mul_of_nonneg_right hle_norm (pow_nonneg r.coe_nonneg n)
  refine ⟨(r : ℝ), NNReal.coe_pos.mpr hr_pos, ?_⟩
  refine (Nat.cast_injective.summable_iff (f := fun g : ℝ ↦
      ‖(HahnSeries.ofPowerSeries ℝ ℂ (TauCeti.taylorSeries h 0)).coeff g‖ * (r : ℝ) ^ g)
    ?_).mp ?_
  · intro g hg
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range (by simpa using hg)]
    simp
  · simpa [Function.comp_def, HahnSeries.ofPowerSeries_apply_coeff, Real.rpow_natCast] using
      hsum_coeff

/-- Every complex meromorphic germ at `0` maps to a convergent real Hahn series. -/
theorem laurentSeries_mem_convergentHahn (φ : TauCeti.meromorphicGerms ℂ 0) :
    IsConvergentHahn (intToRealHahn (TauCeti.meromorphicGerms.laurentSeries 0 φ)) := by
  obtain ⟨f, ⟨N, hN⟩, hφ⟩ := TauCeti.mem_meromorphicGerms_iff.mp φ.2
  have hφ_eq : (φ : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      (fun z ↦ ((z - 0) ^ N)⁻¹ * ((z - 0) ^ N • f z) : ℂ → ℂ) := by
    refine hφ.symm.trans (Germ.coe_eq.mpr ?_)
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.mpr hz))]
  rw [TauCeti.meromorphicGerms.laurentSeries_eq hN hφ_eq, map_mul, intToRealHahn_single,
    intToRealHahn_comp_ofPowerSeries]
  exact isConvergentHahn_mul (isConvergentHahn_single _ 1)
    (isConvergentHahn_ofPowerSeries_of_analyticAt hN)

/-- Canonical `ℂ`-algebra embedding `ℳ_{ℂ,0} →ₐ[ℂ] ℋ_{ℂ,0}` of complex meromorphic germs at
`0` into convergent Hahn germs (`diag:relevant`). -/
noncomputable def meromorphicToConvergentHahn :
    TauCeti.meromorphicGerms ℂ 0 →ₐ[ℂ] convergentHahnSubalgebra :=
  (intToRealHahnAlgHom.comp (TauCeti.meromorphicGerms.laurentSeries 0)).codRestrict
    convergentHahnSubalgebra laurentSeries_mem_convergentHahn

theorem meromorphicToConvergentHahn_def (φ : TauCeti.meromorphicGerms ℂ 0) :
    meromorphicToConvergentHahn φ =
      ⟨intToRealHahn (TauCeti.meromorphicGerms.laurentSeries 0 φ),
        mem_convergentHahnSubalgebra_iff.mpr (laurentSeries_mem_convergentHahn φ)⟩ := by
  rfl

@[simp]
theorem coe_meromorphicToConvergentHahn (φ : TauCeti.meromorphicGerms ℂ 0) :
    (meromorphicToConvergentHahn φ : HahnSeries ℝ ℂ) =
      intToRealHahn (TauCeti.meromorphicGerms.laurentSeries 0 φ) := by
  rfl

theorem meromorphicToConvergentHahn_injective :
    Function.Injective meromorphicToConvergentHahn := fun _ _ h ↦
  TauCeti.meromorphicGerms.laurentSeries_injective
    (intToRealHahn_injective (congrArg Subtype.val h))

/-- Commutativity of the square `𝒪_{ℂ,0} → ℳ_{ℂ,0} → ℂ⸨t⸩` and `𝒪_{ℂ,0} → ℂ⟦t⟧ → ℂ⸨t⸩`
in `diag:relevant`. -/
theorem laurentSeries_toMeromorphicGerms (φ : TauCeti.analyticGerms ℂ 0) :
    TauCeti.meromorphicGerms.laurentSeries 0 (TauCeti.analyticGerms.toMeromorphicGerms 0 φ) =
      HahnSeries.ofPowerSeries ℤ ℂ (TauCeti.analyticGerms.taylorSeriesAlgHom 0 φ) := by
  obtain ⟨f, hf, rfl⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt φ
  rw [TauCeti.analyticGerms.toMeromorphicGerms_ofAnalyticAt,
    TauCeti.meromorphicGerms.laurentSeries_mk_of_analyticAt hf,
    TauCeti.analyticGerms.taylorSeriesAlgHom_ofAnalyticAt]

theorem convergentHahn_toMeromorphicGerms (φ : TauCeti.analyticGerms ℂ 0) :
    (meromorphicToConvergentHahn (TauCeti.analyticGerms.toMeromorphicGerms 0 φ) :
        HahnSeries ℝ ℂ) =
      HahnSeries.ofPowerSeries ℝ ℂ (TauCeti.analyticGerms.taylorSeriesAlgHom 0 φ) := by
  rw [coe_meromorphicToConvergentHahn, laurentSeries_toMeromorphicGerms,
    intToRealHahn_comp_ofPowerSeries]

private lemma mem_support_ofPowerSeries_nat {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    n ∈ (HahnSeries.ofPowerSeries ℕ R f).support ↔ PowerSeries.coeff n f ≠ 0 := by
  rw [mem_support, ne_eq]
  have h : (HahnSeries.ofPowerSeries ℕ R f).coeff n = PowerSeries.coeff n f := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) f n
  rw [h]

/-- `suppMap` commutes with `ofPowerSeries` at exponent monoid `ℕ`. -/
theorem suppMap_ofPowerSeries_nat (f : PowerSeries ℂ) :
    suppMap ℕ ℂ (HahnSeries.ofPowerSeries ℕ ℂ f) =
      HahnSeries.ofPowerSeries ℕ BoolSemifield f.tropSeries := by
  refine boolHahn_ext_support' ?_; ext n
  rw [support_suppMap, mem_support_ofPowerSeries_nat, mem_support_ofPowerSeries_nat,
    PowerSeries.coeff_tropSeries]
  simp only [ne_eq, BoolSemifield.trivialVal_eq_zero_iff]

/-- `suppMap` commutes with `ofPowerSeries` at exponent monoid `ℤ`. -/
theorem suppMap_ofPowerSeries_int (f : PowerSeries ℂ) :
    suppMap ℤ ℂ (HahnSeries.ofPowerSeries ℤ ℂ f) =
      HahnSeries.ofPowerSeries ℤ BoolSemifield f.tropSeries := by
  refine HahnSeries.ext (funext fun z ↦ ?_)
  rw [coeff_suppMap]
  by_cases hz : ∃ n : ℕ, (n : ℤ) = z
  · rcases hz with ⟨n, rfl⟩
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_tropSeries]
  · have hz' : z ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := fun ⟨n, hn⟩ ↦ hz ⟨n, hn⟩
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range hz',
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range hz',
      BoolSemifield.trivialVal_zero]

/-- `suppMap` commutes with `intToRealHahn` and `intToRealBool` (`diag:relevant`). -/
theorem suppMap_intToRealHahn (x : LaurentSeries ℂ) :
    suppMap ℝ ℂ (intToRealHahn x) = intToRealBool (suppMap ℤ ℂ x) := by
  refine boolHahn_ext_support' ?_
  rw [support_suppMap, support_intToRealBool, support_suppMap, intToRealHahn_def,
    HahnSeries.embDomainRingHom_apply, support_embDomain_eq]
  ext r; simp

/-- `suppMap` commutes with `natToIntHahn` and `natToIntBool`. -/
theorem suppMap_natToIntHahn (f : PowerSeries ℂ) :
    suppMap ℤ ℂ (natToIntHahn f) =
      natToIntBool (suppMap ℕ ℂ (HahnSeries.ofPowerSeries ℕ ℂ f)) := by
  refine boolHahn_ext_support' ?_
  rw [support_suppMap, support_natToIntBool, support_suppMap, natToIntHahn_def,
    HahnSeries.ofPowerSeries_apply, support_embDomain_eq]
  ext z
  simp only [Set.mem_image, Nat.castOrderEmbedding_apply]
  refine exists_congr fun n ↦ and_congr_left fun _ ↦ ?_
  rw [mem_support, HahnSeries.coeff_toPowerSeries_symm, mem_support_ofPowerSeries_nat, ne_eq]

/-- `suppMap` commutes with `natToRealHahn` and `natToRealBool`. -/
theorem suppMap_natToRealHahn (f : PowerSeries ℂ) :
    suppMap ℝ ℂ (natToRealHahn f) =
      natToRealBool (suppMap ℕ ℂ (HahnSeries.ofPowerSeries ℕ ℂ f)) := by
  refine boolHahn_ext_support' ?_
  rw [support_suppMap, support_natToRealBool, support_suppMap, natToRealHahn_def,
    HahnSeries.ofPowerSeries_apply, support_embDomain_eq]
  ext r
  simp only [Set.mem_image, Nat.castOrderEmbedding_apply]
  refine exists_congr fun n ↦ and_congr_left fun _ ↦ ?_
  rw [mem_support, HahnSeries.coeff_toPowerSeries_symm, mem_support_ofPowerSeries_nat, ne_eq]

theorem intToRealBool_comp_natToIntBool (φ : HahnSeries ℕ BoolSemifield) :
    intToRealBool (natToIntBool φ) = natToRealBool φ := by
  refine boolHahn_ext_support' ?_
  rw [support_intToRealBool, support_natToIntBool, support_natToRealBool, Set.image_image]
  ext r; simp

theorem orderTop_laurentSeries_zero (φ : TauCeti.meromorphicGerms ℂ 0) :
    (TauCeti.meromorphicGerms.laurentSeries 0 φ).orderTop =
      TauCeti.meromorphicGerms.order φ :=
  TauCeti.meromorphicGerms.orderTop_laurentSeries φ

theorem orderTop_meromorphicToConvergentHahn (φ : TauCeti.meromorphicGerms ℂ 0) :
    (convergentHahnInclusion (meromorphicToConvergentHahn φ)).orderTop =
      WithTop.map Int.cast (TauCeti.meromorphicGerms.order φ) := by
  rw [convergentHahnInclusion_apply, coe_meromorphicToConvergentHahn, orderTop_intToRealHahn,
    orderTop_laurentSeries_zero]

theorem orderTop_natToIntHahn (f : PowerSeries ℂ) :
    (natToIntHahn f).orderTop = ENat.map Nat.cast f.order :=
  PowerSeries.orderTop_coe f

theorem orderTop_natToRealHahn (f : PowerSeries ℂ) :
    (natToRealHahn f).orderTop = WithTop.map Int.cast (ENat.map Nat.cast f.order) := by
  rw [← intToRealHahn_natToIntHahn, orderTop_intToRealHahn, orderTop_natToIntHahn]

/-- Every nonzero formal Laurent series `f ∈ ℂ⸨t⸩` is either regular at `0` (`0 ≤ f.order`,
arising from `PowerSeries ℂ`) or has a pole of order `-f.order > 0` (`GLV.tex:881-885`). -/
theorem laurent_regular_or_pole {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    (0 ≤ f.order ∧ ∃ g : PowerSeries ℂ, HahnSeries.ofPowerSeries ℤ ℂ g = f) ∨
      f.order < 0 := by
  rcases le_or_gt 0 f.order with hge | hlt
  · left
    refine ⟨hge, ?_⟩
    rw [← LaurentSeries.val_le_one_iff_eq_coe,
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order hf, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    omega
  · exact Or.inr hlt

end AnalyticToConvergentHahn

/-! ### 2. Real Hahn derivation `d/dt`, differential monomials, and OADEs (`§5.5`) -/

section RealHahnDerivationAndOADE

/-- Formal derivative `d/dt : ℂ⟦t^ℝ⟧ → ℂ⟦t^ℝ⟧` sending `c t^r ↦ r c t^{r - 1}`, built as
`t⁻¹` times `HahnSeries.weightDerivation` for `ℝ →+ ℂ`. -/
noncomputable def realHahnDeriv : Derivation ℂ (HahnSeries ℝ ℂ) (HahnSeries ℝ ℂ) where
  toFun x := single (-1 : ℝ) (1 : ℂ) *
    HahnSeries.weightDerivation (Complex.ofRealHom.toAddMonoidHom) x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' r x := by
    rw [RingHom.id_apply, Algebra.smul_def, algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, ofPowerSeries_C, C_mul_eq_smul]
    ext g
    simp [coeff_single_mul, mul_left_comm]
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.map_one_eq_zero, mul_zero]
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul]
    ring

theorem realHahnDeriv_def (x : HahnSeries ℝ ℂ) :
    realHahnDeriv x = single (-1 : ℝ) (1 : ℂ) *
      HahnSeries.weightDerivation (Complex.ofRealHom.toAddMonoidHom) x := by rfl

@[simp]
theorem coeff_realHahnDeriv (x : HahnSeries ℝ ℂ) (r : ℝ) :
    (realHahnDeriv x).coeff r = ((r + 1 : ℝ) : ℂ) * x.coeff (r + 1) := by
  rw [realHahnDeriv_def, coeff_single_mul, one_mul, sub_neg_eq_add, coeff_weightDerivation]
  rfl

theorem coeff_realHahnDeriv_sub_one (x : HahnSeries ℝ ℂ) (r : ℝ) :
    (realHahnDeriv x).coeff (r - 1) = (r : ℂ) * x.coeff r := by
  rw [coeff_realHahnDeriv, sub_add_cancel]

@[simp]
theorem realHahnDeriv_single (r : ℝ) (c : ℂ) :
    realHahnDeriv (single r c) = single (r - 1) ((r : ℂ) * c) := by
  ext p; rw [coeff_realHahnDeriv]
  by_cases hp : p = r - 1
  · simp [hp]
  · rw [coeff_single_of_ne hp, coeff_single_of_ne (by rintro rfl; simp at hp), mul_zero]

/-- `suppMap` intertwines `realHahnDeriv` on `ℂ⟦t^ℝ⟧` with `tropDeriv` on `𝔹⟦t^ℝ⟧`. -/
theorem suppMap_realHahnDeriv (x : HahnSeries ℝ ℂ) :
    suppMap ℝ ℂ (realHahnDeriv x) = tropDeriv (suppMap ℝ ℂ x) := by
  refine boolHahn_ext_support' ?_; ext r
  rw [support_suppMap, mem_support, coeff_realHahnDeriv, mem_support_tropDeriv,
    support_suppMap, mem_support, mul_ne_zero_iff, ne_eq, ne_eq, Complex.ofReal_eq_zero]

/-- Iterated intertwining `Supp(d^j Φ / dt^j) = (d/dt)^j Supp(Φ)` on `ℂ⟦t^ℝ⟧`. -/
theorem suppMap_iterate_realHahnDeriv (x : HahnSeries ℝ ℂ) (j : ℕ) :
    suppMap ℝ ℂ (realHahnDeriv^[j] x) = tropDeriv^[j] (suppMap ℝ ℂ x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', suppMap_realHahnDeriv, ih]

theorem orderTop_iterate_realHahnDeriv (x : HahnSeries ℝ ℂ) (j : ℕ) :
    (realHahnDeriv^[j] x).orderTop = (tropDeriv^[j] (suppMap ℝ ℂ x)).orderTop := by
  rw [← orderTop_suppMap, suppMap_iterate_realHahnDeriv]

/-- Evaluation of a differential monomial `E_M(Φ) = ∏_i (d^i Φ / dt^i)^{M i}` in `ℂ⟦t^ℝ⟧`. -/
noncomputable def evalRealHahnMonomial (M : ℕ →₀ ℕ) (Φ : HahnSeries ℝ ℂ) : HahnSeries ℝ ℂ :=
  M.prod fun i m ↦ (realHahnDeriv^[i] Φ) ^ m

theorem evalRealHahnMonomial_def (M : ℕ →₀ ℕ) (Φ : HahnSeries ℝ ℂ) :
    evalRealHahnMonomial M Φ = M.prod fun i m ↦ (realHahnDeriv^[i] Φ) ^ m := by rfl

@[simp]
theorem evalRealHahnMonomial_zero (Φ : HahnSeries ℝ ℂ) : evalRealHahnMonomial 0 Φ = 1 := by
  simp [evalRealHahnMonomial_def]

@[simp]
theorem evalRealHahnMonomial_single (i m : ℕ) (Φ : HahnSeries ℝ ℂ) :
    evalRealHahnMonomial (Finsupp.single i m) Φ = (realHahnDeriv^[i] Φ) ^ m := by
  simp [evalRealHahnMonomial_def]

private lemma orderTop_pow_realHahn (x : HahnSeries ℝ ℂ) (m : ℕ) :
    (x ^ m).orderTop = m • x.orderTop := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

/-- Exact valuation formula `ord_t(E_M(Φ)) = ord_t(E_M(Supp(Φ)))` (`GLV.tex:1429-1430`). -/
theorem orderTop_evalRealHahnMonomial (M : ℕ →₀ ℕ) (Φ : HahnSeries ℝ ℂ) :
    (evalRealHahnMonomial M Φ).orderTop = (diffMonomialEval M (suppMap ℝ ℂ Φ)).orderTop := by
  rw [evalRealHahnMonomial_def, Finsupp.prod, orderTop_diffMonomialEval, Finsupp.sum]
  induction M.support using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, HahnSeries.orderTop_mul,
      orderTop_pow_realHahn, orderTop_iterate_realHahnDeriv, ih]

/-- An ordinary algebraic differential equation (`OADE`) `𝔓 = ∑_{M ∈ S} A_M E_M` with nonzero
Laurent series coefficients `A_M ∈ ℂ⸨t⸩^*` (`GLV.tex:72, 877`). -/
@[ext]
structure OADE where
  /-- Underlying differential monomial support `S`. -/
  support : SupportSet
  /-- Laurent series coefficient `A_M ∈ ℂ⸨t⸩` for each `M ∈ S`. -/
  coeff : support.monomials → LaurentSeries ℂ
  /-- Nonvanishing of every coefficient `A_M ≠ 0`. -/
  coeff_ne_zero : ∀ M, coeff M ≠ 0

/-- Evaluation `𝔓(Φ) = ∑_{M ∈ S} A_M E_M(Φ)` of an OADE at `Φ ∈ ℂ⟦t^ℝ⟧`. -/
noncomputable def evalOADE (𝔓 : OADE) (Φ : HahnSeries ℝ ℂ) : HahnSeries ℝ ℂ :=
  ∑ M ∈ 𝔓.support.monomials.attach,
    intToRealHahn (𝔓.coeff M) * evalRealHahnMonomial M.1 Φ

theorem evalOADE_def (𝔓 : OADE) (Φ : HahnSeries ℝ ℂ) :
    evalOADE 𝔓 Φ = ∑ M ∈ 𝔓.support.monomials.attach,
      intToRealHahn (𝔓.coeff M) * evalRealHahnMonomial M.1 Φ := by rfl

/-- Formal real-Hahn solution set `HSol(𝔓) = { Φ ∈ ℂ⟦t^ℝ⟧ | 𝔓(Φ) = 0 }`. -/
noncomputable def hahnAlgSolSet (𝔓 : OADE) : Set (HahnSeries ℝ ℂ) := { Φ | evalOADE 𝔓 Φ = 0 }

theorem hahnAlgSolSet_def (𝔓 : OADE) : hahnAlgSolSet 𝔓 = { Φ | evalOADE 𝔓 Φ = 0 } := by rfl

@[simp]
theorem mem_hahnAlgSolSet_iff {𝔓 : OADE} {Φ : HahnSeries ℝ ℂ} :
    Φ ∈ hahnAlgSolSet 𝔓 ↔ evalOADE 𝔓 Φ = 0 := Iff.rfl

/-- Set `S(𝔓, 0) ⊆ ℝ` of finite `t`-adic orders of formal Hahn solutions of `𝔓`
(`GLV.tex:850, 1402`). -/
noncomputable def oadeOrders (𝔓 : OADE) : Set ℝ :=
  { r : ℝ | ∃ Φ ∈ hahnAlgSolSet 𝔓, Φ.orderTop = (r : WithTop ℝ) }

theorem oadeOrders_def (𝔓 : OADE) :
    oadeOrders 𝔓 = { r : ℝ | ∃ Φ ∈ hahnAlgSolSet 𝔓, Φ.orderTop = (r : WithTop ℝ) } := by rfl

@[simp]
theorem mem_oadeOrders_iff {𝔓 : OADE} {r : ℝ} :
    r ∈ oadeOrders 𝔓 ↔ ∃ Φ ∈ hahnAlgSolSet 𝔓, Φ.orderTop = (r : WithTop ℝ) := Iff.rfl

/-- Nondegenerate solution orders of `𝔓`: orders of solutions `Φ ∈ HSol(𝔓)` for which at least
one monomial `M ∈ S` satisfies `E_M(Φ) ≠ 0`. -/
noncomputable def nondegOadeOrders (𝔓 : OADE) : Set ℝ :=
  { r : ℝ | ∃ Φ ∈ hahnAlgSolSet 𝔓,
    (∃ M : 𝔓.support.monomials, evalRealHahnMonomial M.1 Φ ≠ 0) ∧
    Φ.orderTop = (r : WithTop ℝ) }

theorem nondegOadeOrders_def (𝔓 : OADE) :
    nondegOadeOrders 𝔓 = { r : ℝ | ∃ Φ ∈ hahnAlgSolSet 𝔓,
      (∃ M : 𝔓.support.monomials, evalRealHahnMonomial M.1 Φ ≠ 0) ∧
      Φ.orderTop = (r : WithTop ℝ) } := by rfl

@[simp]
theorem mem_nondegOadeOrders_iff {𝔓 : OADE} {r : ℝ} :
    r ∈ nondegOadeOrders 𝔓 ↔ ∃ Φ ∈ hahnAlgSolSet 𝔓,
      (∃ M : 𝔓.support.monomials, evalRealHahnMonomial M.1 Φ ≠ 0) ∧
      Φ.orderTop = (r : WithTop ℝ) := Iff.rfl

/-- Tropicalization `trop(𝔓) : S → ℤ` sending `M ↦ ord_t(A_M)` (`GLV.tex:1408`). -/
noncomputable def tropOADE (𝔓 : OADE) : 𝔓.support.monomials → ℤ :=
  fun M ↦ (𝔓.coeff M).order

theorem tropOADE_def (𝔓 : OADE) : tropOADE 𝔓 = fun M ↦ (𝔓.coeff M).order := by rfl

@[simp]
theorem tropOADE_apply (𝔓 : OADE) (M : 𝔓.support.monomials) :
    tropOADE 𝔓 M = (𝔓.coeff M).order := by rfl

end RealHahnDerivationAndOADE

/-! ### 3. Main Painlevé / tropical Hahn theorems and Grigoriev's example (`§5.5`) -/

section TropicalPainleveAndGrigoriev

private lemma orderTop_oadeTerm_eq (𝔓 : OADE) (Φ : HahnSeries ℝ ℂ)
    (M : 𝔓.support.monomials) :
    (intToRealHahn (𝔓.coeff M) * evalRealHahnMonomial M.1 Φ).orderTop =
      otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE 𝔓) (suppMap ℝ ℂ Φ) M := by
  rw [HahnSeries.orderTop_mul, orderTop_intToRealHahn,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (𝔓.coeff_ne_zero M), WithTop.map_coe,
    orderTop_evalRealHahnMonomial, otdeTermOrd_apply, tropOADE_apply]
  cases (diffMonomialEval M.1 (suppMap ℝ ℂ Φ)).orderTop <;> rfl

/-- **Repaired `prop:trop_Hahn` (general form)**: for every formal solution `Φ ∈ HSol(𝔓)`, its
support series `Supp(Φ)` satisfies full tropical vanishing (`= 0_𝕋` or `"=" 0_𝕋`) for
`trop(𝔓)`. -/
theorem isTropVanishing_suppMap_of_mem_hahnAlgSolSet {𝔓 : OADE} {Φ : HahnSeries ℝ ℂ}
    (hΦ : Φ ∈ hahnAlgSolSet 𝔓) :
    IsTropVanishing 𝔓.support.monomials.attach
      (otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE 𝔓) (suppMap ℝ ℂ Φ)) := by
  rw [isTropVanishing_iff]
  set f := otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE 𝔓) (suppMap ℝ ℂ Φ)
  by_cases htop : 𝔓.support.monomials.attach.inf f = ⊤
  · exact Or.inl htop
  right; rw [isBendPoint_iff]; refine ⟨htop, ?_⟩
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
  obtain ⟨M₁, hM₁, hmin₁⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr 𝔓.support.nonempty) f
  have hm₁_val : f M₁ = (r : WithTop ℝ) := by rw [← hmin₁, Finset.inf'_eq_inf, ← hr]
  have hT₁_ord : (intToRealHahn (𝔓.coeff M₁) * evalRealHahnMonomial M₁.1 Φ).orderTop =
      (r : WithTop ℝ) := (orderTop_oadeTerm_eq 𝔓 Φ M₁).trans hm₁_val
  have hT₁_ne : intToRealHahn (𝔓.coeff M₁) * evalRealHahnMonomial M₁.1 Φ ≠ 0 := fun h0 ↦ by
    rw [h0, HahnSeries.orderTop_zero] at hT₁_ord; exact WithTop.top_ne_coe hT₁_ord
  have hc₁_ne : (intToRealHahn (𝔓.coeff M₁) * evalRealHahnMonomial M₁.1 Φ).coeff r ≠ 0 := by
    have ho := HahnSeries.coeff_order_eq_zero.not.mpr hT₁_ne
    have hord : (intToRealHahn (𝔓.coeff M₁) * evalRealHahnMonomial M₁.1 Φ).order = r :=
      WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hT₁_ne).trans hT₁_ord)
    rwa [← hord]
  by_contra hnb
  have huniq : ∀ M ∈ 𝔓.support.monomials.attach, M ≠ M₁ →
      f M ≠ 𝔓.support.monomials.attach.inf f :=
    fun M hM hne heq ↦ hnb ⟨M₁, hM₁, M, hM, hne.symm, by rw [hm₁_val, hr], heq⟩
  have hsum0 : (evalOADE 𝔓 Φ).coeff r = 0 := by
    rw [mem_hahnAlgSolSet_iff.mp hΦ, HahnSeries.coeff_zero]
  rw [evalOADE_def, HahnSeries.coeff_sum, Finset.sum_eq_single M₁ (fun M hM hne ↦ by
    have hlt : (r : WithTop ℝ) <
        (intToRealHahn (𝔓.coeff M) * evalRealHahnMonomial M.1 Φ).orderTop := by
      rw [orderTop_oadeTerm_eq]
      exact hr ▸ lt_of_le_of_ne (Finset.inf_le hM) (huniq M hM hne).symm
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop hlt) (fun h ↦ absurd hM₁ h)] at hsum0
  exact hc₁_ne hsum0

/-- **Repaired `prop:trop_Hahn` (nondegenerate form)**: if `Φ ∈ HSol(𝔓)` and `E_M(Φ) ≠ 0`
for at least one `M ∈ S`, then `Supp(Φ) ∈ HSol(trop(𝔓))`. -/
theorem suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet {𝔓 : OADE} {Φ : HahnSeries ℝ ℂ}
    (hΦ : Φ ∈ hahnAlgSolSet 𝔓)
    (hnd : ∃ M : 𝔓.support.monomials, evalRealHahnMonomial M.1 Φ ≠ 0) :
    suppMap ℝ ℂ Φ ∈ hahnSolSet (tropOADE 𝔓) := by
  rcases isTropVanishing_iff.mp (isTropVanishing_suppMap_of_mem_hahnAlgSolSet hΦ) with
    htop | hbend
  · exfalso
    rcases hnd with ⟨M, hM⟩
    have hA : intToRealHahn (𝔓.coeff M) ≠ 0 := by
      rw [ne_eq, intToRealHahn_eq_zero_iff]; exact 𝔓.coeff_ne_zero M
    have hle := Finset.inf_le (f := otdeTermOrd (AddMonoidHom.id ℝ) (tropOADE 𝔓)
      (suppMap ℝ ℂ Φ)) (Finset.mem_attach _ M)
    rw [htop, top_le_iff, ← orderTop_oadeTerm_eq] at hle
    exact HahnSeries.orderTop_ne_top.mpr (mul_ne_zero hA hM) hle
  · rwa [mem_hahnSolSet_iff, mem_tropSolSet_iff]

/-- **Repaired `prop:trop_Hahn` (zero-order OADE form)**: when `𝔓.support.minOrder = 0`,
every nonzero `Φ ∈ HSol(𝔓)` maps under `Supp` into `HSol(trop(𝔓))`. -/
theorem suppMap_mem_hahnSolSet_of_minOrder_eq_zero {𝔓 : OADE}
    (hmin0 : 𝔓.support.minOrder = 0) {Φ : HahnSeries ℝ ℂ} (hΦ : Φ ∈ hahnAlgSolSet 𝔓)
    (hΦ0 : Φ ≠ 0) :
    suppMap ℝ ℂ Φ ∈ hahnSolSet (tropOADE 𝔓) := by
  obtain ⟨M₀, hM₀, hord₀⟩ := 𝔓.support.exists_eq_minOrder
  rw [hmin0] at hord₀
  have hM₀_single : M₀ = Finsupp.single 0 (M₀ 0) := Finsupp.ext fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hi)]
      by_contra hc; have hle := le_diffOrder_of_ne_zero hc; omega
  have heval_ne : evalRealHahnMonomial M₀ Φ ≠ 0 := by
    rw [hM₀_single, evalRealHahnMonomial_single, Function.iterate_zero_apply]
    exact pow_ne_zero (M₀ 0) hΦ0
  exact suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet hΦ ⟨⟨M₀, hM₀⟩, heval_ne⟩

/-- **Repaired `thm:app_tropical_Painleve` (nondegenerate form)**: nondegenerate OADE solution
orders are contained in `ord_t(HSol_k(trop(𝔓)))`. -/
theorem nondegOadeOrders_subset_elemSolSet_orders (𝔓 : OADE) :
    nondegOadeOrders 𝔓 ⊆
      { r : ℝ | ∃ φ ∈ elemSolSet (AddMonoidHom.id ℝ) (tropOADE 𝔓),
        φ.orderTop = (r : WithTop ℝ) } := by
  rintro r ⟨Φ, hΦ, hnd, hord⟩
  have hsol : suppMap ℝ ℂ Φ ∈ tropSolSet (AddMonoidHom.id ℝ) (tropOADE 𝔓) :=
    mem_hahnSolSet_iff.mp (suppMap_mem_hahnSolSet_of_mem_hahnAlgSolSet hΦ hnd)
  refine ⟨piK 𝔓.support.k (suppMap ℝ ℂ Φ),
    piK_mem_elemSolSet shift_real_exists (AddMonoidHom.id ℝ) hsol, ?_⟩
  rw [orderTop_piK, orderTop_suppMap, hord]

/-- **Repaired `thm:app_tropical_Painleve` (zero-order OADE form)**: when
`𝔓.support.minOrder = 0`, `S(𝔓, 0) ⊆ ord_t(HSol_k(trop(𝔓)))`. -/
theorem oadeOrders_subset_elemSolSet_orders_of_minOrder_eq_zero {𝔓 : OADE}
    (hmin0 : 𝔓.support.minOrder = 0) :
    oadeOrders 𝔓 ⊆
      { r : ℝ | ∃ φ ∈ elemSolSet (AddMonoidHom.id ℝ) (tropOADE 𝔓),
        φ.orderTop = (r : WithTop ℝ) } := by
  rintro r ⟨Φ, hΦ, hord⟩
  have hΦ0 : Φ ≠ 0 := fun h0 ↦ by
    rw [h0, HahnSeries.orderTop_zero] at hord; exact WithTop.top_ne_coe hord
  have hsol : suppMap ℝ ℂ Φ ∈ tropSolSet (AddMonoidHom.id ℝ) (tropOADE 𝔓) :=
    mem_hahnSolSet_iff.mp (suppMap_mem_hahnSolSet_of_minOrder_eq_zero hmin0 hΦ hΦ0)
  refine ⟨piK 𝔓.support.k (suppMap ℝ ℂ Φ),
    piK_mem_elemSolSet shift_real_exists (AddMonoidHom.id ℝ) hsol, ?_⟩
  rw [orderTop_piK, orderTop_suppMap, hord]

/-- Diagram commutativity `ord_t(π_k(Supp(Φ))) = ord_t(Φ)` (`diag:factorization`,
`GLV.tex:1447`). -/
theorem orderTop_piK_suppMap (k : ℕ) (Φ : HahnSeries ℝ ℂ) :
    (piK k (suppMap ℝ ℂ Φ)).orderTop = Φ.orderTop := by
  rw [orderTop_piK, orderTop_suppMap]

/-- **Coherent order property** (`GLV.tex:1461-1463`): every elementary `k`-solution `φ` of
order in `[k - 1]` contains a unique minimal solution `ψ ∈ μ(HSol(P))` with
`ord_t(ψ) = ord_t(φ)`. -/
def CoherentOrderProperty {S : SupportSet} (P : S.monomials → ℤ) : Prop :=
  ∀ φ ∈ elemSolSet (AddMonoidHom.id ℝ) P, IsInitNat ℝ S.k φ.order →
    ∃! ψ ∈ minSolSet (hahnSolSet P), ψ.support ⊆ φ.support ∧ ψ.orderTop = φ.orderTop

theorem coherentOrderProperty_def {S : SupportSet} (P : S.monomials → ℤ) :
    CoherentOrderProperty P =
      (∀ φ ∈ elemSolSet (AddMonoidHom.id ℝ) P, IsInitNat ℝ S.k φ.order →
        ∃! ψ ∈ minSolSet (hahnSolSet P),
          ψ.support ⊆ φ.support ∧ ψ.orderTop = φ.orderTop) := by rfl

theorem coherentOrderProperty_iff {S : SupportSet} {P : S.monomials → ℤ} :
    CoherentOrderProperty P ↔
      ∀ φ ∈ elemSolSet (AddMonoidHom.id ℝ) P, IsInitNat ℝ S.k φ.order →
        ∃! ψ ∈ minSolSet (hahnSolSet P),
          ψ.support ⊆ φ.support ∧ ψ.orderTop = φ.orderTop := Iff.rfl

/-- Under `CoherentOrderProperty P`, every `φ ∈ HSol_k(P)` contains a unique minimal solution
`ψ ∈ μ(HSol(P))` with `ord_t(ψ) = ord_t(φ)`. -/
theorem existsUnique_minSol_of_coherent {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) {φ : HahnSeries ℝ BoolSemifield}
    (hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P) :
    ∃! ψ ∈ minSolSet (hahnSolSet P), ψ.support ⊆ φ.support ∧ ψ.orderTop = φ.orderTop := by
  by_cases hinit : IsInitNat ℝ S.k φ.order
  · exact hcoh φ hφ hinit
  · have hφ_sol : φ ∈ hahnSolSet P := mem_hahnSolSet_iff.mpr (mem_elemSolSet_iff _ |>.mp hφ).1
    have hφ_pi : piK S.k φ = φ := (mem_elemSolSet_iff _ |>.mp hφ).2
    have hφ0 : φ ≠ 0 := fun h0 ↦
      zero_notMem_tropSolSet (AddMonoidHom.id ℝ) P (h0 ▸ mem_hahnSolSet_iff.mp hφ_sol)
    have hφ_supp : φ.support = {φ.order} := by
      conv_lhs => rw [← hφ_pi, piK_of_not_isInitNat hφ0 hinit]
      exact support_single_of_ne one_ne_zero
    have hφ_min : φ ∈ minSolSet (hahnSolSet P) := by
      refine mem_minSolSet_iff.mpr ⟨hφ_sol, fun ψ hψ hsub ↦ ?_⟩
      have hψ0 : ψ ≠ 0 := fun h0 ↦
        zero_notMem_tropSolSet (AddMonoidHom.id ℝ) P (h0 ▸ mem_hahnSolSet_iff.mp hψ)
      obtain ⟨g, hg⟩ := support_nonempty_iff.mpr hψ0
      have hgo : g = φ.order := Set.mem_singleton_iff.mp ((hφ_supp ▸ hsub) hg)
      refine boolHahn_ext_support' (subset_antisymm hsub ?_)
      rw [hφ_supp, Set.singleton_subset_iff]; exact hgo ▸ hg
    refine ⟨φ, ⟨hφ_min, Set.Subset.rfl, rfl⟩, fun ψ ⟨hψ_min, hsub, _⟩ ↦
      (mem_minSolSet_iff.mp hφ_min).2 ψ (minSolSet_subset _ hψ_min) hsub⟩

/-- Factorization map `min : HSol_k(P) → μ(HSol(P))` under `CoherentOrderProperty P`
(`Prop L1467`, `diag:factorization:2`). Returns `0` outside `elemSolSet (AddMonoidHom.id ℝ) P`. -/
noncomputable def coherentMinMap {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) (φ : HahnSeries ℝ BoolSemifield) :
    HahnSeries ℝ BoolSemifield := by
  classical
  exact if hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P then
    (existsUnique_minSol_of_coherent hcoh hφ).choose
  else 0

theorem coherentMinMap_def {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) (φ : HahnSeries ℝ BoolSemifield) :
    coherentMinMap hcoh φ = (by
      classical
      exact if hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P then
        (existsUnique_minSol_of_coherent hcoh hφ).choose
      else 0) := by rfl

theorem coherentMinMap_mem_minSolSet {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) {φ : HahnSeries ℝ BoolSemifield}
    (hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P) :
    coherentMinMap hcoh φ ∈ minSolSet (hahnSolSet P) := by
  rw [coherentMinMap_def]; split_ifs
  exact (existsUnique_minSol_of_coherent hcoh hφ).choose_spec.1.1

theorem coherentMinMap_support_subset {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) {φ : HahnSeries ℝ BoolSemifield}
    (hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P) :
    (coherentMinMap hcoh φ).support ⊆ φ.support := by
  rw [coherentMinMap_def]; split_ifs
  exact (existsUnique_minSol_of_coherent hcoh hφ).choose_spec.1.2.1

theorem orderTop_coherentMinMap {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) {φ : HahnSeries ℝ BoolSemifield}
    (hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P) :
    (coherentMinMap hcoh φ).orderTop = φ.orderTop := by
  rw [coherentMinMap_def]; split_ifs
  exact (existsUnique_minSol_of_coherent hcoh hφ).choose_spec.1.2.2

theorem coherentMinMap_eq_of_mem {S : SupportSet} {P : S.monomials → ℤ}
    (hcoh : CoherentOrderProperty P) {φ ψ : HahnSeries ℝ BoolSemifield}
    (hφ : φ ∈ elemSolSet (AddMonoidHom.id ℝ) P) (hψ : ψ ∈ minSolSet (hahnSolSet P))
    (hsub : ψ.support ⊆ φ.support) (hord : ψ.orderTop = φ.orderTop) :
    coherentMinMap hcoh φ = ψ := by
  rw [coherentMinMap_def]; split_ifs
  exact ((existsUnique_minSol_of_coherent hcoh hφ).choose_spec.2 ψ ⟨hψ, hsub, hord⟩).symm

/-- **Repaired `Prop L1467` (nondegenerate form)**: under `CoherentOrderProperty (trop(𝔓))`,
nondegenerate OADE orders factor through `ord_t(μ(HSol(trop(𝔓))))`. -/
theorem nondegOadeOrders_subset_minSolSet_orders_of_coherent {𝔓 : OADE}
    (hcoh : CoherentOrderProperty (tropOADE 𝔓)) :
    nondegOadeOrders 𝔓 ⊆
      { r : ℝ | ∃ ψ ∈ minSolSet (hahnSolSet (tropOADE 𝔓)),
        ψ.orderTop = (r : WithTop ℝ) } := by
  rintro r hr
  obtain ⟨φ, hφ, hφ_ord⟩ := nondegOadeOrders_subset_elemSolSet_orders 𝔓 hr
  exact ⟨coherentMinMap hcoh φ, coherentMinMap_mem_minSolSet hcoh hφ,
    (orderTop_coherentMinMap hcoh hφ).trans hφ_ord⟩

/-- **Repaired `Prop L1467` (zero-order OADE form)**: when `𝔓.support.minOrder = 0` and
`CoherentOrderProperty (trop(𝔓))` holds, `S(𝔓, 0) ⊆ ord_t(μ(HSol(trop(𝔓))))`. -/
theorem oadeOrders_subset_minSolSet_orders_of_coherent {𝔓 : OADE}
    (hmin0 : 𝔓.support.minOrder = 0) (hcoh : CoherentOrderProperty (tropOADE 𝔓)) :
    oadeOrders 𝔓 ⊆
      { r : ℝ | ∃ ψ ∈ minSolSet (hahnSolSet (tropOADE 𝔓)),
        ψ.orderTop = (r : WithTop ℝ) } := by
  rintro r hr
  obtain ⟨φ, hφ, hφ_ord⟩ := oadeOrders_subset_elemSolSet_orders_of_minOrder_eq_zero hmin0 hr
  exact ⟨coherentMinMap hcoh φ, coherentMinMap_mem_minSolSet hcoh hφ,
    (orderTop_coherentMinMap hcoh hφ).trans hφ_ord⟩

/-! #### Grigoriev's example (`ex_Grigoriev`, `GLV.tex:1485-1516`, Table `tab:placeholder`) -/

private lemma single_one_ne_zero (i : ℕ) : (Finsupp.single i 1 : ℕ →₀ ℕ) ≠ 0 := fun h ↦ by
  have := DFunLike.congr_fun h i; simp at this

private lemma single_one_inj {i j : ℕ} (h : Finsupp.single i 1 = Finsupp.single j 1) :
    i = j := by
  by_contra hij; have := DFunLike.congr_fun h i; simp [hij] at this

/-- Support set `S = {y₀, y₂, y₃}` of order `k = 3` for Grigoriev's example `ex_Grigoriev`. -/
noncomputable def grigorievSupport : SupportSet where
  k := 3
  hk := by decide
  monomials := {Finsupp.single 0 1, Finsupp.single 2 1, Finsupp.single 3 1}
  zero_notMem := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(single_one_ne_zero 0).symm, (single_one_ne_zero 2).symm,
      (single_one_ne_zero 3).symm⟩
  one_lt_card := by
    have hne : ∀ {a b : ℕ}, a ≠ b → Finsupp.single a 1 ≠ Finsupp.single b 1 :=
      fun hab h ↦ hab (single_one_inj h)
    rw [Finset.card_insert_of_notMem
        (by simp [hne (by decide : 0 ≠ 2), hne (by decide : 0 ≠ 3)]),
      Finset.card_insert_of_notMem (by simp [hne (by decide : 2 ≠ 3)]), Finset.card_singleton]
    decide
  order_le := fun M hM i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl <;>
      have hi' := Finsupp.support_single_subset hi <;>
      simp only [Finset.mem_singleton] at hi' <;> omega
  exists_order_eq := ⟨Finsupp.single 3 1, by simp, by simp⟩

theorem grigorievSupport_k : grigorievSupport.k = 3 := by rfl

theorem mem_grigorievSupport_iff {M : ℕ →₀ ℕ} :
    M ∈ grigorievSupport.monomials ↔
      M = Finsupp.single 0 1 ∨ M = Finsupp.single 2 1 ∨ M = Finsupp.single 3 1 := by
  simp [grigorievSupport]

/-- Grigoriev's OTDE `P = t^5 y₀ + t^2 y₂ + y₃` (`ex_Grigoriev`, `GLV.tex:1489`). -/
noncomputable def grigorievP : grigorievSupport.monomials → ℤ := fun M ↦
  if M.1 = Finsupp.single 0 1 then 5
  else if M.1 = Finsupp.single 2 1 then 2
  else 0

theorem grigorievP_def :
    grigorievP = fun M : grigorievSupport.monomials ↦
      if M.1 = Finsupp.single 0 1 then 5
      else if M.1 = Finsupp.single 2 1 then 2
      else 0 := by rfl

/-- Variable `y₀` in `grigorievSupport`. -/
noncomputable def grigorievY₀ : grigorievSupport.monomials :=
  ⟨Finsupp.single 0 1, mem_grigorievSupport_iff.mpr (Or.inl rfl)⟩

/-- Variable `y₂` in `grigorievSupport`. -/
noncomputable def grigorievY₂ : grigorievSupport.monomials :=
  ⟨Finsupp.single 2 1, mem_grigorievSupport_iff.mpr (Or.inr (Or.inl rfl))⟩

/-- Variable `y₃` in `grigorievSupport`. -/
noncomputable def grigorievY₃ : grigorievSupport.monomials :=
  ⟨Finsupp.single 3 1, mem_grigorievSupport_iff.mpr (Or.inr (Or.inr rfl))⟩

private lemma grigorievP_y0 : grigorievP grigorievY₀ = 5 := by simp [grigorievP_def, grigorievY₀]

private lemma grigorievP_y2 : grigorievP grigorievY₂ = 2 := by
  have h20 : Finsupp.single 2 1 ≠ Finsupp.single 0 1 :=
    fun h ↦ absurd (single_one_inj h) (by decide)
  simp [grigorievP_def, grigorievY₂, h20]

private lemma grigorievP_y3 : grigorievP grigorievY₃ = 0 := by
  have h30 : Finsupp.single 3 1 ≠ Finsupp.single 0 1 :=
    fun h ↦ absurd (single_one_inj h) (by decide)
  have h32 : Finsupp.single 3 1 ≠ Finsupp.single 2 1 :=
    fun h ↦ absurd (single_one_inj h) (by decide)
  simp [grigorievP_def, grigorievY₃, h30, h32]

private lemma grigorievY_ne :
    grigorievY₀ ≠ grigorievY₂ ∧ grigorievY₀ ≠ grigorievY₃ ∧ grigorievY₂ ≠ grigorievY₃ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have h1 := single_one_inj (congrArg Subtype.val h) <;> omega

private lemma grigoriev_mem_cases (M : grigorievSupport.monomials) :
    M = grigorievY₀ ∨ M = grigorievY₂ ∨ M = grigorievY₃ := by
  rcases mem_grigorievSupport_iff.mp M.2 with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Or.inl (Subtype.ext h))
  · exact Or.inr (Or.inr (Subtype.ext h))

private lemma nsmul_one_lt {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) {a b : ℕ} (hab : a < b) :
    a • (1 : Γ) < b • (1 : Γ) := by
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
    · exact (ih h).trans ((lt_add_of_pos_right _ hpos1).trans_eq (succ_nsmul 1 b).symm)
    · exact (lt_add_of_pos_right _ hpos1).trans_eq (succ_nsmul 1 a).symm

private lemma orderTop_iterate_tropDeriv_single {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hone : toReal 1 = 1) (i j : ℕ) :
    WithTop.map toReal (tropDeriv^[j] (single (i • (1 : Γ)) (1 : BoolSemifield))).orderTop =
      if j ≤ i then (((i - j : ℕ) : ℝ) : WithTop ℝ) else ⊤ := by
  have htoReal_nat : ∀ n : ℕ, toReal (n • (1 : Γ)) = n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [succ_nsmul, map_add, ih, hone]
  have hinj : Function.Injective (fun n : ℕ ↦ n • (1 : Γ)) := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (nsmul_one_lt hpos1 h).ne
    · rfl
    · exact absurd hab.symm (nsmul_one_lt hpos1 h).ne
  split_ifs with hji
  · have hmem : (i - j) • (1 : Γ) ∈
        (tropDeriv^[j] (single (i • (1 : Γ)) (1 : BoolSemifield))).support := by
      rw [mem_support_iterate_tropDeriv, support_single_of_ne one_ne_zero,
        Set.mem_singleton_iff, ← add_nsmul, Nat.sub_add_cancel hji]
      exact ⟨rfl, fun m hm heq ↦ by have := hinj heq; omega⟩
    have hle : ∀ g ∈ (tropDeriv^[j] (single (i • (1 : Γ)) (1 : BoolSemifield))).support,
        (i - j) • (1 : Γ) ≤ g := fun g hg ↦ by
      obtain ⟨hg', _⟩ := (mem_support_iterate_tropDeriv _ j g).mp hg
      rw [support_single_of_ne one_ne_zero, Set.mem_singleton_iff] at hg'
      exact (add_right_cancel (hg'.trans (by rw [← add_nsmul, Nat.sub_add_cancel hji]))).ge
    rw [HahnSeries.orderTop_eq_of_le hmem hle, WithTop.map_coe, htoReal_nat]
  · have hzero : tropDeriv^[j] (single (i • (1 : Γ)) (1 : BoolSemifield)) = 0 := by
      rw [← support_eq_empty_iff]; ext g
      simp only [Set.mem_empty_iff_false, iff_false]; intro hg
      obtain ⟨hg', hna⟩ := (mem_support_iterate_tropDeriv _ j g).mp hg
      rw [support_single_of_ne one_ne_zero, Set.mem_singleton_iff] at hg'
      exact hna i (lt_of_not_ge hji) hg'
    rw [hzero, HahnSeries.orderTop_zero, WithTop.map_top]

private lemma orderTop_add_bool {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    (x y : HahnSeries Γ BoolSemifield) :
    (x + y).orderTop = x.orderTop ⊓ y.orderTop := by
  classical
  by_cases hx : x = 0; · subst hx; simp
  by_cases hy : y = 0; · subst hy; simp
  have hxy : x + y ≠ 0 := fun h0 ↦ by
    have he : (x + y).support = ∅ := h0 ▸ support_zero
    rw [support_bool_add, Set.union_empty_iff] at he
    exact hx (support_eq_empty_iff.mp he.1)
  refine le_antisymm (le_inf ?_ ?_) ?_
  · rw [← order_eq_orderTop_of_ne_zero hx]
    exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp
      (support_bool_add (φ := x) (ψ := y) ▸ Or.inl ((mem_support _ _).mpr
        (HahnSeries.coeff_order_eq_zero.not.mpr hx))))
  · rw [← order_eq_orderTop_of_ne_zero hy]
    exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp
      (support_bool_add (φ := x) (ψ := y) ▸ Or.inr ((mem_support _ _).mpr
        (HahnSeries.coeff_order_eq_zero.not.mpr hy))))
  · have hm : (x + y).order ∈ (x + y).support :=
      (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hxy)
    rw [← order_eq_orderTop_of_ne_zero hxy]
    rw [support_bool_add] at hm
    rcases hm with hm | hm
    · exact inf_le_of_left_le (orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hm))
    · exact inf_le_of_right_le (orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hm))

private lemma map_inf_withTop {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] (toReal : Γ →+ ℝ)
    (hmono : StrictMono toReal) (a b : WithTop Γ) :
    WithTop.map toReal (a ⊓ b) = WithTop.map toReal a ⊓ WithTop.map toReal b := by
  cases a with
  | top => cases b <;> simp
  | coe a => cases b with
    | top => simp
    | coe b =>
      rw [← WithTop.coe_min, WithTop.map_coe, hmono.monotone.map_min, WithTop.coe_min]; rfl

private lemma withTop_add_min (c : ℝ) (a b : WithTop ℝ) :
    (c : WithTop ℝ) + (a ⊓ b) = ((c : WithTop ℝ) + a) ⊓ ((c : WithTop ℝ) + b) := by
  cases a with
  | top => cases b <;> simp
  | coe a => cases b with
    | top => simp
    | coe b =>
      rw [← WithTop.coe_min, ← WithTop.coe_add, add_min, WithTop.coe_min,
        ← WithTop.coe_add, ← WithTop.coe_add]

private lemma otdeTermOrd_grigoriev_add {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) (hmono : StrictMono toReal)
    (φ ψ : HahnSeries Γ BoolSemifield) (M : grigorievSupport.monomials) :
    otdeTermOrd toReal grigorievP (φ + ψ) M =
      otdeTermOrd toReal grigorievP φ M ⊓ otdeTermOrd toReal grigorievP ψ M := by
  have hit_add : ∀ n : ℕ, tropDeriv^[n] (φ + ψ) = tropDeriv^[n] φ + tropDeriv^[n] ψ :=
    fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, tropDeriv_add]
  rcases grigoriev_mem_cases M with rfl | rfl | rfl <;>
    simp only [otdeTermOrd_apply, grigorievY₀, grigorievY₂, grigorievY₃,
      diffMonomialEval_single, pow_one, hit_add, orderTop_add_bool,
      map_inf_withTop toReal hmono, withTop_add_min]

private lemma grigoriev_otdeTermOrd_single {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hone : toReal 1 = 1) (i : ℕ) :
    otdeTermOrd toReal grigorievP (single (i • (1 : Γ)) 1) grigorievY₀ =
      (((5 + i : ℕ) : ℝ) : WithTop ℝ) ∧
    otdeTermOrd toReal grigorievP (single (i • (1 : Γ)) 1) grigorievY₂ =
      (if 2 ≤ i then (((i : ℕ) : ℝ) : WithTop ℝ) else ⊤) ∧
    otdeTermOrd toReal grigorievP (single (i • (1 : Γ)) 1) grigorievY₃ =
      (if 3 ≤ i then (((i - 3 : ℕ) : ℝ) : WithTop ℝ) else ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [otdeTermOrd_apply, grigorievP_y0, show grigorievY₀.1 = Finsupp.single 0 1 from rfl,
      diffMonomialEval_single, pow_one,
      orderTop_iterate_tropDeriv_single hpos1 toReal hone i 0]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ← WithTop.coe_add]
    congr 1; push_cast; ring
  · rw [otdeTermOrd_apply, grigorievP_y2, show grigorievY₂.1 = Finsupp.single 2 1 from rfl,
      diffMonomialEval_single, pow_one,
      orderTop_iterate_tropDeriv_single hpos1 toReal hone i 2]
    split_ifs with h
    · rw [← WithTop.coe_add]; congr 1; exact_mod_cast (by omega : (2 : ℤ) + ((i - 2 : ℕ) : ℤ) = i)
    · simp
  · rw [otdeTermOrd_apply, grigorievP_y3, show grigorievY₃.1 = Finsupp.single 3 1 from rfl,
      diffMonomialEval_single, pow_one,
      orderTop_iterate_tropDeriv_single hpos1 toReal hone i 3]
    split_ifs <;> simp

/-- All 7 rows (`i = 0, 1, 2, 3, 5, 8, 9`) of Table `tab:placeholder` in `ex_Grigoriev`
(`GLV.tex:1490-1505`) for `P = t^5 y₀ + t^2 y₂ + y₃`. -/
theorem grigoriev_table_monomials :
    let row (i : ℕ) :=
      (otdeTermOrd (Nat.castAddMonoidHom ℝ) grigorievP (single i 1) grigorievY₀,
       otdeTermOrd (Nat.castAddMonoidHom ℝ) grigorievP (single i 1) grigorievY₂,
       otdeTermOrd (Nat.castAddMonoidHom ℝ) grigorievP (single i 1) grigorievY₃)
    row 0 = (5, ⊤, ⊤) ∧ row 1 = (6, ⊤, ⊤) ∧ row 2 = (7, 2, ⊤) ∧
      row 3 = (8, 3, 0) ∧ row 5 = (10, 5, 2) ∧ row 8 = (13, 8, 5) ∧
      row 9 = (14, 9, 6) := by
  have hs := fun i : ℕ ↦
    grigoriev_otdeTermOrd_single Nat.one_pos (Nat.castAddMonoidHom ℝ) Nat.cast_one i
  simp only [smul_eq_mul, mul_one] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · dsimp only; rcases hs _ with ⟨h0, h2, h3⟩; rw [h0, h2, h3]; norm_num

private lemma grigoriev_not_bend_of_unique {f : grigorievSupport.monomials → WithTop ℝ}
    {m : grigorievSupport.monomials}
    (huniq : ∀ n : grigorievSupport.monomials, n ≠ m → f m < f n) :
    ¬ IsBendPoint grigorievSupport.monomials.attach f := by
  rw [isBendPoint_iff]
  rintro ⟨_, x, _, y, _, hxy, hfx, hfy⟩
  have hle := Finset.inf_le (f := f) (Finset.mem_attach _ m)
  exact hxy ((by_contra fun hne ↦ (hle.trans_lt (huniq x hne)).ne' hfx : x = m).trans
    (by_contra fun hne ↦ (hle.trans_lt (huniq y hne)).ne' hfy : y = m).symm)

private lemma grigoriev_bend_of_pair {f : grigorievSupport.monomials → WithTop ℝ}
    {a b c : grigorievSupport.monomials} (hab : a ≠ b) (hfa : f a ≠ ⊤)
    (heq : f a = f b) (hle : f a ≤ f c)
    (hall : ∀ M : grigorievSupport.monomials, M = a ∨ M = b ∨ M = c) :
    IsBendPoint grigorievSupport.monomials.attach f := by
  have hinf : grigorievSupport.monomials.attach.inf f = f a := by
    refine le_antisymm (Finset.inf_le (Finset.mem_attach _ a)) (Finset.le_inf fun M _ ↦ ?_)
    rcases hall M with rfl | rfl | rfl
    · exact le_rfl
    · exact heq.le
    · exact hle
  rw [isBendPoint_iff, hinf]
  exact ⟨hfa, a, Finset.mem_attach _ _, b, Finset.mem_attach _ _, hab, rfl, heq.symm⟩

private lemma grigoriev_single_notMem_tropSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hone : toReal 1 = 1) (i : ℕ) :
    single (i • (1 : Γ)) (1 : BoolSemifield) ∉ tropSolSet toReal grigorievP := by
  rw [mem_tropSolSet_iff]
  obtain ⟨h0, h2, h3⟩ := grigoriev_otdeTermOrd_single hpos1 toReal hone i
  rcases Nat.lt_trichotomy i 2 with hi2 | rfl | hi2
  · have h2f : ¬ (2 ≤ i) := by omega
    have h3f : ¬ (3 ≤ i) := by omega
    refine grigoriev_not_bend_of_unique (m := grigorievY₀) fun n hn ↦ ?_
    rcases grigoriev_mem_cases n with rfl | rfl | rfl
    · exact absurd rfl hn
    · simp only [h0, h2, h2f, ↓reduceIte]; exact WithTop.coe_lt_top _
    · simp only [h0, h3, h3f, ↓reduceIte]; exact WithTop.coe_lt_top _
  · refine grigoriev_not_bend_of_unique (m := grigorievY₂) fun n hn ↦ ?_
    rcases grigoriev_mem_cases n with rfl | rfl | rfl
    · rw [h0, h2]; norm_num [-WithTop.coe_ofNat, WithTop.coe_lt_coe]
    · exact absurd rfl hn
    · rw [h2, h3]; norm_num [-WithTop.coe_ofNat, WithTop.coe_lt_top]
  · have h3t : 3 ≤ i := by omega
    refine grigoriev_not_bend_of_unique (m := grigorievY₃) fun n hn ↦ ?_
    rcases grigoriev_mem_cases n with rfl | rfl | rfl
    · simp only [h0, h3, h3t, ↓reduceIte]
      exact WithTop.coe_lt_coe.mpr (by exact_mod_cast (by omega : i - 3 < 5 + i))
    · simp only [h2, h3, hi2.le, h3t, ↓reduceIte]
      exact WithTop.coe_lt_coe.mpr (by exact_mod_cast (by omega : i - 3 < i))
    · exact absurd rfl hn

private lemma grigoriev_pair_minimal {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hone : toReal 1 = 1) {a b : ℕ}
    (hsol : single (a • (1 : Γ)) 1 + single (b • (1 : Γ)) 1 ∈ tropSolSet toReal grigorievP) :
    single (a • (1 : Γ)) 1 + single (b • (1 : Γ)) 1 ∈
      minSolSet (tropSolSet toReal grigorievP) := by
  refine mem_minSolSet_iff.mpr ⟨hsol, fun ψ hψ hsub ↦ ?_⟩
  have hψ0 : ψ ≠ 0 := fun h0 ↦ zero_notMem_tropSolSet toReal grigorievP (h0 ▸ hψ)
  have hsupp_ab :
      (single (a • (1 : Γ)) (1 : BoolSemifield) + single (b • (1 : Γ)) 1).support =
        {a • (1 : Γ), b • (1 : Γ)} := by
    rw [support_bool_add, support_single_of_ne one_ne_zero, support_single_of_ne one_ne_zero]
    ext g; simp; tauto
  have hsub' : ψ.support ⊆ {a • (1 : Γ), b • (1 : Γ)} := hsupp_ab ▸ hsub
  have hnot_single : ∀ c : ℕ, ψ.support ⊆ {c • (1 : Γ)} → False := fun c hsub_c ↦ by
    obtain ⟨g, hg⟩ := support_nonempty_iff.mpr hψ0
    have hgc := Set.mem_singleton_iff.mp (hsub_c hg)
    have hsc : (single (c • (1 : Γ)) (1 : BoolSemifield)).support = {c • (1 : Γ)} :=
      support_single_of_ne one_ne_zero
    have hψ_eq : ψ = single (c • (1 : Γ)) 1 := boolHahn_ext_support'
      (hsc ▸ subset_antisymm hsub_c (Set.singleton_subset_iff.mpr (hgc ▸ hg)))
    exact grigoriev_single_notMem_tropSolSet hpos1 toReal hone c (hψ_eq ▸ hψ)
  have ha_mem : a • (1 : Γ) ∈ ψ.support := by_contra fun hna ↦
    hnot_single b fun g hg ↦ (hsub' hg).resolve_left (fun h ↦ hna (h ▸ hg))
  have hb_mem : b • (1 : Γ) ∈ ψ.support := by_contra fun hnb ↦
    hnot_single a fun g hg ↦ (hsub' hg).resolve_right (fun h ↦ hnb (h ▸ hg))
  refine boolHahn_ext_support' (subset_antisymm hsub ?_)
  rw [hsupp_ab]; rintro g (rfl | rfl) <;> assumption

private lemma grigoriev_pair_mem_tropSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hmono : StrictMono toReal) (hone : toReal 1 = 1)
    {a b : ℕ} (ha : a = 0 ∧ b = 8 ∨ a = 1 ∧ b = 9 ∨ a = 2 ∧ b = 5) :
    single (a • (1 : Γ)) 1 + single (b • (1 : Γ)) 1 ∈ tropSolSet toReal grigorievP := by
  rw [mem_tropSolSet_iff]
  have hs := fun i ↦ grigoriev_otdeTermOrd_single hpos1 toReal hone i
  have hadd := otdeTermOrd_grigoriev_add toReal hmono
    (single (a • (1 : Γ)) 1) (single (b • (1 : Γ)) 1)
  have hall₁ : ∀ M : grigorievSupport.monomials,
      M = grigorievY₀ ∨ M = grigorievY₃ ∨ M = grigorievY₂ := fun M ↦ by
    rcases grigoriev_mem_cases M with rfl | rfl | rfl <;> tauto
  have hall₂ : ∀ M : grigorievSupport.monomials,
      M = grigorievY₂ ∨ M = grigorievY₃ ∨ M = grigorievY₀ := fun M ↦ by
    rcases grigoriev_mem_cases M with rfl | rfl | rfl <;> tauto
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hs 0 with ⟨ha0, ha2, ha3⟩; rcases hs 8 with ⟨hb0, hb2, hb3⟩
    refine grigoriev_bend_of_pair grigorievY_ne.2.1 ?_ ?_ ?_ hall₁ <;>
      simp only [hadd, ha0, ha2, ha3, hb0, hb2, hb3] <;>
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_le_coe]
  · rcases hs 1 with ⟨ha0, ha2, ha3⟩; rcases hs 9 with ⟨hb0, hb2, hb3⟩
    refine grigoriev_bend_of_pair grigorievY_ne.2.1 ?_ ?_ ?_ hall₁ <;>
      simp only [hadd, ha0, ha2, ha3, hb0, hb2, hb3] <;>
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_le_coe]
  · rcases hs 2 with ⟨ha0, ha2, ha3⟩; rcases hs 5 with ⟨hb0, hb2, hb3⟩
    refine grigoriev_bend_of_pair grigorievY_ne.2.2 ?_ ?_ ?_ hall₂ <;>
      simp only [hadd, ha0, ha2, ha3, hb0, hb2, hb3] <;>
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_le_coe]

/-- The three minimal solutions `1 + t^8`, `t + t^9`, `t^2 + t^5` in `μ(Sol(P))` for
Grigoriev's example `ex_Grigoriev` (`GLV.tex:1506-1515`). -/
theorem grigoriev_minimal_sols :
    (single 0 (1 : BoolSemifield) + single 8 1) ∈ minSolSet (natSolSet grigorievP) ∧
    (single 1 (1 : BoolSemifield) + single 9 1) ∈ minSolSet (natSolSet grigorievP) ∧
    (single 2 (1 : BoolSemifield) + single 5 1) ∈ minSolSet (natSolSet grigorievP) := by
  have toNatMin : ∀ {φ : HahnSeries ℕ BoolSemifield},
      φ ∈ minSolSet (tropSolSet (Nat.castAddMonoidHom ℝ) grigorievP) →
      φ ∈ minSolSet (natSolSet grigorievP) := fun h ↦ by
    rw [mem_minSolSet_iff] at h ⊢
    exact ⟨mem_natSolSet_iff.mpr h.1, fun ψ hψ hs ↦ h.2 ψ (mem_natSolSet_iff.mp hψ) hs⟩
  refine ⟨toNatMin ?_, toNatMin ?_, toNatMin ?_⟩
  · simpa using grigoriev_pair_minimal Nat.one_pos (Nat.castAddMonoidHom ℝ) Nat.cast_one
      (grigoriev_pair_mem_tropSolSet Nat.one_pos (Nat.castAddMonoidHom ℝ)
        Nat.strictMono_cast Nat.cast_one (Or.inl ⟨rfl, rfl⟩))
  · simpa using grigoriev_pair_minimal Nat.one_pos (Nat.castAddMonoidHom ℝ) Nat.cast_one
      (grigoriev_pair_mem_tropSolSet Nat.one_pos (Nat.castAddMonoidHom ℝ)
        Nat.strictMono_cast Nat.cast_one (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · simpa using grigoriev_pair_minimal Nat.one_pos (Nat.castAddMonoidHom ℝ) Nat.cast_one
      (grigoriev_pair_mem_tropSolSet Nat.one_pos (Nat.castAddMonoidHom ℝ)
        Nat.strictMono_cast Nat.cast_one (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private lemma grigoriev_triple_mem_elemSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (hpos1 : (0 : Γ) < 1) (toReal : Γ →+ ℝ)
    (hmono : StrictMono toReal) (hone : toReal 1 = 1) :
    single (1 • (1 : Γ)) 1 + single (2 • (1 : Γ)) 1 + single (5 • (1 : Γ)) 1 ∈
      elemSolSet toReal grigorievP := by
  let φ : HahnSeries Γ BoolSemifield :=
    single (1 • (1 : Γ)) 1 + single (2 • (1 : Γ)) 1 + single (5 • (1 : Γ)) 1
  have h12 : 1 • (1 : Γ) < 2 • (1 : Γ) := nsmul_one_lt hpos1 (by decide)
  have h25 : 2 • (1 : Γ) < 5 • (1 : Γ) := nsmul_one_lt hpos1 (by decide)
  have h15 : 1 • (1 : Γ) < 5 • (1 : Γ) := h12.trans h25
  have h01 : (0 : Γ) < 1 • (1 : Γ) := by simpa using hpos1
  have h05 : (0 : Γ) < 5 • (1 : Γ) := h01.trans h15
  have hsupp_φ : φ.support = {1 • (1 : Γ), 2 • (1 : Γ), 5 • (1 : Γ)} := by
    simp only [φ, support_bool_add, support_single_of_ne one_ne_zero]; ext g; simp; tauto
  have hordTop_φ : φ.orderTop = ((1 • (1 : Γ) : Γ) : WithTop Γ) := by
    simp only [φ, orderTop_add_bool, orderTop_single one_ne_zero]
    rw [inf_of_le_left (WithTop.coe_le_coe.mpr h12.le),
      inf_of_le_left (WithTop.coe_le_coe.mpr h15.le)]
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    rw [h0, HahnSeries.orderTop_zero] at hordTop_φ; simp at hordTop_φ
  have hord_φ : φ.order = 1 • (1 : Γ) := by
    rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, WithTop.coe_inj] at hordTop_φ
  have hinit_φ : IsInitNat Γ grigorievSupport.k φ.order := by
    rw [hord_φ, grigorievSupport_k]; exact isInitNat_iff.mpr ⟨1, by decide, rfl⟩
  have h5_not : ¬ IsInitNat Γ 3 (5 • (1 : Γ)) := fun hni ↦ by
    obtain ⟨n, hn, heq⟩ := isInitNat_iff.mp hni
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · simp only [zero_nsmul] at heq; exact h05.ne heq.symm
    · exact h15.ne heq.symm
    · exact h25.ne heq.symm
  have htail_eq : { g ∈ φ.support | ¬ IsInitNat Γ grigorievSupport.k g } = {5 • (1 : Γ)} := by
    rw [hsupp_φ, grigorievSupport_k]; ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨Or.inr (Or.inr h), h ▸ h5_not⟩⟩
    rintro ⟨rfl | rfl | rfl, hni⟩
    · exact absurd (isInitNat_iff.mpr ⟨1, by decide, rfl⟩) hni
    · exact absurd (isInitNat_iff.mpr ⟨2, by decide, rfl⟩) hni
    · rfl
  have htail_ne : { g ∈ φ.support | ¬ IsInitNat Γ grigorievSupport.k g }.Nonempty := by
    rw [htail_eq]; exact Set.singleton_nonempty _
  have hq_min :
      (φ.isWF_support.mono (Set.sep_subset φ.support _)).min htail_ne = 5 • (1 : Γ) := by
    set wf := φ.isWF_support.mono (Set.sep_subset φ.support _)
    exact le_antisymm (wf.min_le htail_ne (by rw [htail_eq]; rfl))
      ((Set.mem_singleton_iff.mp (htail_eq ▸ wf.min_mem htail_ne)).ge)
  have hpi : piK grigorievSupport.k φ = φ := by
    apply boolHahn_ext_support'
    rw [support_piK_of_tail_nonempty hφ0 hinit_φ htail_ne, hq_min, hsupp_φ, grigorievSupport_k]
    ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨n, hn, hm, _, rfl⟩); · exact Or.inr (Or.inr rfl)
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · simp only [zero_nsmul] at hm
        rcases hm with h' | h' | h'
        exacts [absurd h' h01.ne, absurd h' (h01.trans h12).ne, absurd h' h05.ne]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      exacts [Or.inr ⟨1, by decide, by simp, h15, rfl⟩,
        Or.inr ⟨2, by decide, by simp, h25, rfl⟩, Or.inl rfl]
  have hsol : φ ∈ tropSolSet toReal grigorievP := by
    rw [mem_tropSolSet_iff]
    have hs := fun i ↦ grigoriev_otdeTermOrd_single hpos1 toReal hone i
    have hadd := otdeTermOrd_grigoriev_add toReal hmono
    rcases hs 1 with ⟨h10, h12', h13⟩; rcases hs 2 with ⟨h20, h22, h23⟩
    rcases hs 5 with ⟨h50, h52, h53⟩
    have hall₂ : ∀ M : grigorievSupport.monomials,
        M = grigorievY₂ ∨ M = grigorievY₃ ∨ M = grigorievY₀ := fun M ↦ by
      rcases grigoriev_mem_cases M with rfl | rfl | rfl <;> tauto
    refine grigoriev_bend_of_pair grigorievY_ne.2.2 ?_ ?_ ?_ hall₂ <;>
      simp only [φ, hadd, h10, h12', h13, h20, h22, h23, h50, h52, h53] <;>
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_le_coe]
  exact (mem_elemSolSet_iff toReal).mpr ⟨hsol, hpi⟩

private lemma grigoriev_real_pairs_notMem_hahnSolSet :
    (single (1 : ℝ) 1 + single (2 : ℝ) 1 ∉ hahnSolSet grigorievP) ∧
    (single (1 : ℝ) 1 + single (5 : ℝ) 1 ∉ hahnSolSet grigorievP) := by
  have hs := fun i ↦
    grigoriev_otdeTermOrd_single (Γ := ℝ) zero_lt_one (AddMonoidHom.id ℝ) rfl i
  have hadd := otdeTermOrd_grigoriev_add (Γ := ℝ) (AddMonoidHom.id ℝ) strictMono_id
  rcases hs 1 with ⟨h10, h12, h13⟩; rcases hs 2 with ⟨h20, h22, h23⟩
  rcases hs 5 with ⟨h50, h52, h53⟩
  simp only [nsmul_eq_mul, mul_one, Nat.cast_one] at h10 h12 h13
  simp only [nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h20 h22 h23 h50 h52 h53
  constructor
  · rw [mem_hahnSolSet_iff, mem_tropSolSet_iff]
    refine grigoriev_not_bend_of_unique (m := grigorievY₂) fun n hn ↦ ?_
    rcases grigoriev_mem_cases n with rfl | rfl | rfl
    · simp_rw [hadd, h10, h12, h20, h22]
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_lt_coe]
    · exact absurd rfl hn
    · simp_rw [hadd, h12, h13, h22, h23]
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_lt_top]
  · rw [mem_hahnSolSet_iff, mem_tropSolSet_iff]
    refine grigoriev_not_bend_of_unique (m := grigorievY₃) fun n hn ↦ ?_
    rcases grigoriev_mem_cases n with rfl | rfl | rfl
    · simp_rw [hadd, h10, h13, h50, h53]
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_lt_coe]
    · simp_rw [hadd, h12, h13, h52, h53]
      norm_num [-WithTop.coe_ofNat, -WithTop.coe_zero, -WithTop.coe_one, WithTop.coe_lt_coe]
    · exact absurd rfl hn

/-- In Grigoriev's example `ex_Grigoriev` (`GLV.tex:1515`), `φ = t + t^2 + t^5` is an elementary
`3`-solution, is NOT minimal, strictly contains `t^2 + t^5` (with `ord(t^2 + t^5) = 2 > 1 =
ord(φ)`), and `grigorievP` does NOT satisfy `CoherentOrderProperty`. -/
theorem grigoriev_elem_not_minimal_not_coherent :
    let φ : HahnSeries ℕ BoolSemifield := single 1 1 + single 2 1 + single 5 1
    let ψ : HahnSeries ℕ BoolSemifield := single 2 1 + single 5 1
    φ ∈ elemSolSet (Nat.castAddMonoidHom ℝ) grigorievP ∧
    φ ∉ minSolSet (natSolSet grigorievP) ∧
    (ψ ∈ minSolSet (natSolSet grigorievP) ∧ ψ.support ⊂ φ.support ∧ φ.order < ψ.order) ∧
    ¬ CoherentOrderProperty grigorievP := by
  dsimp only
  let φ : HahnSeries ℕ BoolSemifield := single 1 1 + single 2 1 + single 5 1
  let ψ : HahnSeries ℕ BoolSemifield := single 2 1 + single 5 1
  have hφ_el : φ ∈ elemSolSet (Nat.castAddMonoidHom ℝ) grigorievP := by
    simpa [φ] using grigoriev_triple_mem_elemSolSet Nat.one_pos (Nat.castAddMonoidHom ℝ)
      Nat.strictMono_cast Nat.cast_one
  have hψ_min : ψ ∈ minSolSet (natSolSet grigorievP) := grigoriev_minimal_sols.2.2
  have hsupp_φ : φ.support = {1, 2, 5} := by
    simp only [φ, support_bool_add, support_single_of_ne one_ne_zero]; ext n; simp; tauto
  have hsupp_ψ : ψ.support = {2, 5} := by
    simp only [ψ, support_bool_add, support_single_of_ne one_ne_zero]; ext n; simp; tauto
  have hsub_ss : ψ.support ⊂ φ.support := by
    rw [hsupp_ψ, hsupp_φ, Set.ssubset_iff_subset_ne]
    refine ⟨by intro x hx; simp at hx ⊢; tauto, fun hEq ↦ ?_⟩
    have h1 : (1 : ℕ) ∈ ({2, 5} : Set ℕ) := hEq ▸ (by simp : (1 : ℕ) ∈ ({1, 2, 5} : Set ℕ))
    simp at h1
  have hφ_not_min : φ ∉ minSolSet (natSolSet grigorievP) := fun hmin ↦
    hsub_ss.ne (congrArg HahnSeries.support
      ((mem_minSolSet_iff.mp hmin).2 ψ (minSolSet_subset _ hψ_min) hsub_ss.1))
  have hord_lt : φ.order < ψ.order := by
    have htop1 : φ.orderTop = (1 : WithTop ℕ) := by
      simp [φ, orderTop_add_bool, orderTop_single one_ne_zero]
    have htop2 : ψ.orderTop = (2 : WithTop ℕ) := by
      dsimp only [ψ]
      rw [orderTop_add_bool, orderTop_single one_ne_zero, orderTop_single one_ne_zero]; decide
    have hφ0 : φ ≠ 0 := fun h0 ↦ by rw [h0, orderTop_zero] at htop1; simp at htop1
    have hψ0 : ψ ≠ 0 := fun h0 ↦ by rw [h0, orderTop_zero] at htop2; simp at htop2
    rw [WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hφ0).trans htop1),
      WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hψ0).trans htop2)]
    decide
  refine ⟨hφ_el, hφ_not_min, ⟨hψ_min, hsub_ss, hord_lt⟩, ?_⟩
  intro hcoh
  let φR : HahnSeries ℝ BoolSemifield := single 1 1 + single 2 1 + single 5 1
  let ψR : HahnSeries ℝ BoolSemifield := single 2 1 + single 5 1
  have hφR_el : φR ∈ elemSolSet (AddMonoidHom.id ℝ) grigorievP := by
    simpa [φR] using grigoriev_triple_mem_elemSolSet zero_lt_one (AddMonoidHom.id ℝ)
      strictMono_id rfl
  have hsupp_φR : φR.support = {1, 2, 5} := by
    simp only [φR, support_bool_add, support_single_of_ne one_ne_zero]; ext r; simp; tauto
  have hφR_top : φR.orderTop = (1 : WithTop ℝ) := by
    simp only [φR, orderTop_add_bool, orderTop_single one_ne_zero]; norm_num
  have hφR0 : φR ≠ 0 := fun h0 ↦ by rw [h0, orderTop_zero] at hφR_top; simp at hφR_top
  have hord_φR : φR.order = 1 :=
    WithTop.coe_inj.mp ((HahnSeries.order_eq_orderTop_of_ne_zero hφR0).trans hφR_top)
  have hinit_φR : IsInitNat ℝ grigorievSupport.k φR.order := by
    rw [hord_φR, grigorievSupport_k]; exact isInitNat_real.mpr ⟨1, by decide, by norm_num⟩
  obtain ⟨η, ⟨hη_min, hη_sub, hη_ord⟩, -⟩ := hcoh φR hφR_el hinit_φR
  have hη0 : η ≠ 0 := fun h0 ↦ zero_notMem_tropSolSet (AddMonoidHom.id ℝ) grigorievP
    (h0 ▸ mem_hahnSolSet_iff.mp (minSolSet_subset _ hη_min))
  have h1_mem : (1 : ℝ) ∈ η.support := by
    have hm := (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hη0)
    have ho : η.order = 1 := WithTop.coe_inj.mp
      ((HahnSeries.order_eq_orderTop_of_ne_zero hη0).trans (hη_ord.trans hφR_top))
    rwa [ho] at hm
  have hη_sub' : η.support ⊆ {1, 2, 5} := hsupp_φR ▸ hη_sub
  by_cases h2_mem : (2 : ℝ) ∈ η.support <;> by_cases h5_mem : (5 : ℝ) ∈ η.support
  · have hη_eq : η = φR := boolHahn_ext_support' (subset_antisymm hη_sub (by
      rw [hsupp_φR]; rintro r (rfl | rfl | rfl) <;> assumption))
    have hψR_sol : ψR ∈ hahnSolSet grigorievP := mem_hahnSolSet_iff.mpr <| by
      simpa [ψR] using grigoriev_pair_mem_tropSolSet zero_lt_one (AddMonoidHom.id ℝ)
        strictMono_id rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hψR_sub : ψR.support ⊆ η.support := by
      rw [hη_eq, hsupp_φR]; simp only [ψR, support_bool_add, support_single_of_ne one_ne_zero]
      rintro r (rfl | rfl) <;> simp
    have hEq := (mem_minSolSet_iff.mp hη_min).2 ψR hψR_sol hψR_sub
    have h1_not : (1 : ℝ) ∉ ψR.support := by
      simp only [ψR, support_bool_add, support_single_of_ne one_ne_zero]; norm_num
    exact h1_not (hEq ▸ h1_mem)
  · have hη_eq : η = single 1 1 + single 2 1 := boolHahn_ext_support' <| by
      ext r; simp only [support_bool_add, support_single_of_ne one_ne_zero,
        Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ by rcases hη_sub' hr with rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    exact grigoriev_real_pairs_notMem_hahnSolSet.1 (hη_eq ▸ minSolSet_subset _ hη_min)
  · have hη_eq : η = single 1 1 + single 5 1 := boolHahn_ext_support' <| by
      ext r; simp only [support_bool_add, support_single_of_ne one_ne_zero,
        Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ by rcases hη_sub' hr with rfl | rfl | rfl <;> tauto,
        by rintro (rfl | rfl) <;> assumption⟩
    exact grigoriev_real_pairs_notMem_hahnSolSet.2 (hη_eq ▸ minSolSet_subset _ hη_min)
  · have hη_eq : η = single (1 : ℝ) 1 := boolHahn_ext_support' <| by
      ext r; simp only [support_single_of_ne one_ne_zero, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ by rcases hη_sub' hr with rfl | rfl | rfl <;> tauto,
        fun hr ↦ hr ▸ h1_mem⟩
    have hnot := grigoriev_single_notMem_tropSolSet zero_lt_one (AddMonoidHom.id ℝ) rfl 1
    simp only [one_nsmul] at hnot
    exact hnot (hη_eq ▸ mem_hahnSolSet_iff.mp (minSolSet_subset _ hη_min))

end TropicalPainleveAndGrigoriev

end Papers.arxiv_2606_21829
