module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Polarization and Averaged Rooted Density Bounds

Polarization estimates for the symmetrized multilinear defect form `B_W` and resulting
`L^1` / cut-norm bounds for the averaged rooted densities `R_H` and `M_H` from Jun Yue's
paper *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».polarizationB`, `Papers.«arxiv-2610.39317».polarizationB_def`,
  `Papers.«arxiv-2610.39317».polarizationB_nonneg`, `Papers.«arxiv-2610.39317».polarizationB_pos`:
  The polarization constant `b_r = (r!)⁻¹ ∑_{k=1}^r \binom{r}{k} k^r` and basic sign facts.
* `Papers.«arxiv-2610.39317».multilinear_polarization`: Algebraic polarization identity for
  symmetric multilinear maps on finite vertex sets.
* `Papers.«arxiv-2610.39317».lemma_polarization`,
  `Papers.«arxiv-2610.39317».abs_multilinearDefectForm_le_of_hereditaryDefect`: Polarization bound
  `|B_W(f_1, ..., f_r)| ≤ b_r ξ` from diagonal / hereditary defect bounds.
* `Papers.«arxiv-2610.39317».integral_mul_avgRootedOneDensity_eq`,
  `Papers.«arxiv-2610.39317».kernelRectIntegral_avgRootedTwoDensity_eq`: Integral pairings of
  `R_H` and `M_H` expressed via `multilinearDefectForm`.
* `Papers.«arxiv-2610.39317».corollary_rooted`: Bounds `‖R_H‖_1 ≤ 2 b_r ξ` and
  `‖M_H‖_□ ≤ b_r ξ`.

## Source correspondence

Section 2.1 (`\label{sec:polarization}`, `\label{lem:polarization}`, and `\label{cor:rooted}`)
of `linear_quasirandomness_clean.tex` (`arXiv:2610.39317`).
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section PolarizationConstant

/-- Polarization constant `b_r = (r!)⁻¹ ∑_{k=1}^r \binom{r}{k} k^r`. -/
noncomputable def polarizationB (r : ℕ) : ℝ :=
  ((Nat.factorial r : ℕ) : ℝ)⁻¹ *
    ∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * (k : ℝ) ^ r

/-- Defining formula for `polarizationB`. -/
theorem polarizationB_def (r : ℕ) :
    polarizationB r =
      ((Nat.factorial r : ℕ) : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * (k : ℝ) ^ r := by
  rfl

/-- The polarization constant `polarizationB r` is nonnegative for every `r`. -/
theorem polarizationB_nonneg (r : ℕ) : 0 ≤ polarizationB r := by
  rw [polarizationB_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- The polarization constant `polarizationB r` is strictly positive for `0 < r`. -/
theorem polarizationB_pos {r : ℕ} (hr : 0 < r) : 0 < polarizationB r := by
  rw [polarizationB_def]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos r))) ?_
  refine Finset.sum_pos' (fun k _ ↦ by positivity) ?_
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩, ?_⟩
  have hchoose : (0 : ℝ) < (Nat.choose r 1 : ℝ) := by
    rw [Nat.choose_one_right]
    exact Nat.cast_pos.mpr hr
  positivity

end PolarizationConstant

section MultilinearPolarization

private lemma symmDiff_singleton_card_neg_one_pow {U : Type*} [Fintype U] [DecidableEq U]
    (x₀ : U) (I : Finset U) :
    (-1 : ℝ) ^ (Fintype.card U - (symmDiff I {x₀}).card) =
      -((-1 : ℝ) ^ (Fintype.card U - I.card)) := by
  have hle : I.card ≤ Fintype.card U := Finset.card_le_univ I
  by_cases hx : x₀ ∈ I
  · have hsd : symmDiff I {x₀} = I.erase x₀ := by
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hy : y = x₀ <;> simp [hy, hx]
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨x₀, hx⟩
    have hcard : (symmDiff I {x₀}).card = I.card - 1 := by
      rw [hsd, Finset.card_erase_of_mem hx]
    have hexp : Fintype.card U - (I.card - 1) = (Fintype.card U - I.card) + 1 := by omega
    rw [hcard, hexp, pow_succ]
    ring
  · have hsd : symmDiff I {x₀} = insert x₀ I := by
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hy : y = x₀ <;> simp [hy, hx]
    have hlt : I.card < Fintype.card U := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card
        (Finset.ssubset_univ_iff.mpr fun huniv ↦ hx (huniv ▸ Finset.mem_univ _))
    have hcard : (symmDiff I {x₀}).card = I.card + 1 := by
      rw [hsd, Finset.card_insert_of_notMem hx]
    have hexp : Fintype.card U - I.card = (Fintype.card U - (I.card + 1)) + 1 := by omega
    rw [hcard, hexp, pow_succ]
    ring

/-- Symmetric multilinear polarization identity:
`r! B(f) = ∑_{I ⊆ U} (-1)^{r - |I|} B(∑_{u ∈ I} f_u, ..., ∑_{u ∈ I} f_u)`. -/
theorem multilinear_polarization {U E : Type*} [Fintype U]
    [AddCommMonoid E] [Module ℝ E]
    (B : MultilinearMap (RingHom.id ℝ) (fun _ : U ↦ E) ℝ)
    (hB : ∀ σ : Equiv.Perm U, ∀ f : U → E, B (f ∘ σ) = B f) (f : U → E) :
    ((Nat.factorial (Fintype.card U) : ℕ) : ℝ) * B f =
      ∑ I : Finset U, (-1 : ℝ) ^ (Fintype.card U - I.card) * B (fun _ ↦ ∑ u ∈ I, f u) := by
  classical
  have hI : ∀ I : Finset U, B (fun _ ↦ ∑ u ∈ I, f u) =
      ∑ τ : U → U, (if ∀ v, τ v ∈ I then (1 : ℝ) else 0) * B (f ∘ τ) := by
    intro I
    rw [B.map_sum_finset (fun _ u ↦ f u) (fun _ ↦ I)]
    have hfilt : Fintype.piFinset (fun _ : U ↦ I) =
        Finset.univ.filter (fun τ : U → U ↦ ∀ v, τ v ∈ I) := by
      ext τ
      simp [Fintype.mem_piFinset]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs <;> simp [Function.comp_def]
  have hswap :
      (∑ I : Finset U, (-1 : ℝ) ^ (Fintype.card U - I.card) * B (fun _ ↦ ∑ u ∈ I, f u)) =
        ∑ τ : U → U,
          (∑ I : Finset U, if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0) *
            B (f ∘ τ) := by
    calc
      (∑ I : Finset U, (-1 : ℝ) ^ (Fintype.card U - I.card) * B (fun _ ↦ ∑ u ∈ I, f u))
          = ∑ I : Finset U, ∑ τ : U → U,
              (-1 : ℝ) ^ (Fintype.card U - I.card) *
                ((if ∀ v, τ v ∈ I then (1 : ℝ) else 0) * B (f ∘ τ)) := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [hI I, Finset.mul_sum]
      _ = ∑ τ : U → U, ∑ I : Finset U,
              (-1 : ℝ) ^ (Fintype.card U - I.card) *
                ((if ∀ v, τ v ∈ I then (1 : ℝ) else 0) * B (f ∘ τ)) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            split_ifs <;> ring
  have hinner_surj : ∀ τ : U → U, Function.Surjective τ →
      (∑ I : Finset U, if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0) = 1 := by
    intro τ hsurj
    have huniq : ∀ I : Finset U, (∀ v, τ v ∈ I) ↔ I = Finset.univ := by
      intro I
      constructor
      · intro h
        ext x
        obtain ⟨v, rfl⟩ := hsurj x
        exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ h v⟩
      · rintro rfl v
        exact Finset.mem_univ _
    have hsum : (∑ I : Finset U,
        if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0) =
        if ∀ v, τ v ∈ (Finset.univ : Finset U) then
          (-1 : ℝ) ^ (Fintype.card U - (Finset.univ : Finset U).card) else 0 := by
      refine Finset.sum_eq_single_of_mem (Finset.univ : Finset U) (Finset.mem_univ _) ?_
      intro I _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd ((huniq I).mp h) hne
    rw [hsum, Finset.card_univ, Nat.sub_self, pow_zero]
    simp
  have hinner_nsurj : ∀ τ : U → U, ¬ Function.Surjective τ →
      (∑ I : Finset U, if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0) = 0 := by
    intro τ hnsurj
    simp only [Function.Surjective, not_forall, not_exists] at hnsurj
    obtain ⟨x₀, hx₀⟩ := hnsurj
    let e : Finset U ≃ Finset U :=
      { toFun := fun I ↦ symmDiff I {x₀}
        invFun := fun I ↦ symmDiff I {x₀}
        left_inv := fun I ↦ by ext y; simp
        right_inv := fun I ↦ by ext y; simp }
    let g : Finset U → ℝ := fun I ↦
      if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0
    have hneg : ∀ I : Finset U, g (e I) = -g I := by
      intro I
      have heqv : (∀ v, τ v ∈ symmDiff I {x₀}) ↔ ∀ v, τ v ∈ I := by
        refine forall_congr' fun v ↦ ?_
        simp [Finset.mem_symmDiff, hx₀ v]
      dsimp only [g, e]
      split_ifs with h1 h2 h2
      · exact symmDiff_singleton_card_neg_one_pow x₀ I
      · exact absurd (heqv.mp h1) h2
      · exact absurd (heqv.mpr h2) h1
      · ring
    have hsum : ∑ I : Finset U, g I = ∑ I : Finset U, g (e I) :=
      (Equiv.sum_comp e g).symm
    have hsum_neg : ∑ I : Finset U, g (e I) = -∑ I : Finset U, g I := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith
  have hB_surj : ∀ τ : U → U, Function.Surjective τ → B (f ∘ τ) = B f := by
    intro τ hsurj
    let σ : Equiv.Perm U := Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hsurj)
    change B (f ∘ (σ : U → U)) = B f
    exact hB σ f
  have hcard_surj :
      (Finset.univ.filter (fun τ : U → U ↦ Function.Surjective τ)).card =
        Nat.factorial (Fintype.card U) := by
    rw [← Fintype.card_perm]
    symm
    refine Finset.card_bij (fun σ _ ↦ (σ : U → U)) ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
    · intro σ₁ _ σ₂ _ heq
      exact Equiv.Perm.ext (congrFun heq)
    · intro τ hτ
      have hsurj : Function.Surjective τ := (Finset.mem_filter.mp hτ).2
      exact ⟨Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp hsurj),
        Finset.mem_univ _, rfl⟩
  rw [hswap]
  have hfilt :
      (∑ τ : U → U,
        (∑ I : Finset U, if ∀ v, τ v ∈ I then (-1 : ℝ) ^ (Fintype.card U - I.card) else 0) *
          B (f ∘ τ)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : U → U ↦ Function.Surjective τ), B f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hsurj : Function.Surjective τ
    · simp only [hsurj, ↓reduceIte, hinner_surj τ hsurj, one_mul, hB_surj τ hsurj]
    · simp only [hsurj, ↓reduceIte, hinner_nsurj τ hsurj, zero_mul]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, hcard_surj]

end MultilinearPolarization

section PolarizationLemma

private lemma weightedHomDensity_update_add {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ)
    (m : U → Ω → ℝ) (i : U) (g₁ g₂ : Ω → ℝ) :
    weightedHomDensity μ H W (Function.update m i (g₁ + g₂)) =
      weightedHomDensity μ H W (Function.update m i g₁) +
        weightedHomDensity μ H W (Function.update m i g₂) := by
  simp only [weightedHomDensity_def]
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hprod : ∀ h : Ω → ℝ,
      (∏ u : U, Function.update m i h u (x u)) =
        h (x i) * ∏ u ∈ Finset.univ.erase i, m u (x u) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ Function.update m i h u (x u))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hprod (g₁ + g₂), hprod g₁, hprod g₂, Pi.add_apply]
  ring

private lemma weightedHomDensity_update_smul {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [DecidableEq U] (μ : Measure Ω)
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ)
    (m : U → Ω → ℝ) (i : U) (c : ℝ) (g : Ω → ℝ) :
    weightedHomDensity μ H W (Function.update m i (c • g)) =
      c * weightedHomDensity μ H W (Function.update m i g) := by
  simp only [weightedHomDensity_def]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hprod : ∀ h : Ω → ℝ,
      (∏ u : U, Function.update m i h u (x u)) =
        h (x i) * ∏ u ∈ Finset.univ.erase i, m u (x u) := by
    intro h
    rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ Function.update m i h u (x u))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  rw [hprod (c • g), hprod g, Pi.smul_apply, smul_eq_mul]
  ring

private lemma update_comp_perm {U α : Type*} [DecidableEq U] (σ : Equiv.Perm U)
    (m : U → α) (i : U) (g : α) :
    (fun u ↦ Function.update m i g (σ u)) = Function.update (fun u ↦ m (σ u)) (σ⁻¹ i) g := by
  ext u
  by_cases hu : u = σ⁻¹ i
  · subst hu
    simp
  · have hsu : σ u ≠ i := fun h ↦ hu (by simp [← h])
    rw [Function.update_of_ne hsu, Function.update_of_ne hu]

private noncomputable def multilinearDefectFormMap {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [instU : DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : U ↦ (Ω → ℝ)) ℝ where
  toFun f := multilinearDefectForm μ H W p f
  map_update_add' := by
    intro d m i g₁ g₂
    obtain rfl : d = instU := Subsingleton.elim _ _
    simp only [multilinearDefectForm_def]
    have hsum :
        (∑ σ : Equiv.Perm U,
          weightedHomDensity μ H W (fun u ↦ Function.update m i (g₁ + g₂) (σ u))) =
        (∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ Function.update m i g₁ (σ u))) +
        (∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ Function.update m i g₂ (σ u))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [update_comp_perm, update_comp_perm, update_comp_perm]
      exact weightedHomDensity_update_add μ H W (fun u ↦ m (σ u)) (σ⁻¹ i) g₁ g₂
    have hprod : (∏ u : U, ∫ x, Function.update m i (g₁ + g₂) u x ∂μ) =
        (∏ u : U, ∫ x, Function.update m i g₁ u x ∂μ) +
          (∏ u : U, ∫ x, Function.update m i g₂ u x ∂μ) := by
      have hterm : ∀ h : Ω → ℝ,
          (∏ u : U, ∫ x, Function.update m i h u x ∂μ) =
            (∫ x, h x ∂μ) * ∏ u ∈ Finset.univ.erase i, ∫ x, m u x ∂μ := by
        intro h
        rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ ∫ x, Function.update m i h u x ∂μ)
          (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [hterm (g₁ + g₂), hterm g₁, hterm g₂]
      simp only [Pi.add_apply]
      rw [integral_add Integrable.of_finite Integrable.of_finite]
      ring
    rw [hsum, hprod]
    ring
  map_update_smul' := by
    intro d m i c g
    obtain rfl : d = instU := Subsingleton.elim _ _
    simp only [multilinearDefectForm_def]
    have hsum :
        (∑ σ : Equiv.Perm U,
          weightedHomDensity μ H W (fun u ↦ Function.update m i (c • g) (σ u))) =
        c * ∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ Function.update m i g (σ u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [update_comp_perm, update_comp_perm]
      exact weightedHomDensity_update_smul μ H W (fun u ↦ m (σ u)) (σ⁻¹ i) c g
    have hprod : (∏ u : U, ∫ x, Function.update m i (c • g) u x ∂μ) =
        c * ∏ u : U, ∫ x, Function.update m i g u x ∂μ := by
      have hterm : ∀ h : Ω → ℝ,
          (∏ u : U, ∫ x, Function.update m i h u x ∂μ) =
            (∫ x, h x ∂μ) * ∏ u ∈ Finset.univ.erase i, ∫ x, m u x ∂μ := by
        intro h
        rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ ∫ x, Function.update m i h u x ∂μ)
          (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
      rw [hterm (c • g), hterm g]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]
      ring
    rw [hsum, hprod]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

private lemma multilinearDefectFormMap_symm {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    (τ : Equiv.Perm U) (f : U → Ω → ℝ) :
    multilinearDefectFormMap μ H W p (f ∘ τ) = multilinearDefectFormMap μ H W p f := by
  dsimp only [multilinearDefectFormMap, MultilinearMap.coe_mk]
  rw [multilinearDefectForm_def, multilinearDefectForm_def]
  have hsum : (∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ (f ∘ τ) (σ u))) =
      ∑ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ f (σ u)) := by
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
    rfl
  have hprod : (∏ u : U, ∫ x, (f ∘ τ) u x ∂μ) = ∏ u : U, ∫ x, f u x ∂μ :=
    Fintype.prod_equiv τ _ _ fun _ ↦ rfl
  rw [hsum, hprod]

private lemma multilinearDefectForm_isEmpty {Ω U : Type*} [MeasurableSpace Ω]
    [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    (hU : IsEmpty U) (f : U → Ω → ℝ) :
    multilinearDefectForm μ H W p f = 0 := by
  rw [multilinearDefectForm_def]
  have hedge : H.edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u _ => exact hU.elim u
  have hperm : Fintype.card (Equiv.Perm U) = 1 := by
    rw [Fintype.card_perm, Fintype.card_eq_zero, Nat.factorial_zero]
  have hcard : Fintype.card U = 0 := Fintype.card_eq_zero
  have hprod : (∏ u : U, ∫ x, f u x ∂μ) = 1 :=
    Finset.prod_eq_one fun u _ ↦ hU.elim u
  have hdens : ∀ σ : Equiv.Perm U, weightedHomDensity μ H W (fun u ↦ f (σ u)) = 1 := by
    intro σ
    rw [weightedHomDensity_def]
    have hfun : (fun x : U → Ω ↦ (∏ e ∈ H.edgeFinset, kernelEdgeFactor W x e) *
        ∏ u : U, f (σ u) (x u)) = fun _ ↦ 1 := by
      ext x
      rw [hedge, Finset.prod_empty, one_mul, Finset.prod_eq_one fun u _ ↦ hU.elim u]
    rw [hfun, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hedge, Finset.card_empty, pow_zero, one_mul, hprod]
  simp_rw [hdens]
  rw [Finset.sum_const, Finset.card_univ, hperm, hcard, Nat.factorial_zero]
  norm_num

/-- Polarization estimate for `multilinearDefectForm`: bounding diagonal values on
`[0, 1]`-valued functions by `ξ` yields `|B_W(f_1, ..., f_r)| ≤ b_r ξ` for all
`[0, 1]`-valued tuples `(f_1, ..., f_r)`. -/
theorem lemma_polarization {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p ξ : ℝ)
    (hdiag : ∀ g : Ω → ℝ, (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) →
      |multilinearDefectForm μ H W p (fun _ ↦ g)| ≤ ξ)
    (f : U → Ω → ℝ) (hf : ∀ u x, f u x ∈ Set.Icc (0 : ℝ) 1) :
    |multilinearDefectForm μ H W p f| ≤ polarizationB (Fintype.card U) * ξ := by
  by_cases hU : IsEmpty U
  · have hzero : multilinearDefectForm μ H W p f = 0 :=
      multilinearDefectForm_isEmpty μ H W p hU f
    have hcard : Fintype.card U = 0 := Fintype.card_eq_zero
    rw [hzero, abs_zero, hcard, polarizationB_def, Finset.Icc_eq_empty (by norm_num)]
    simp
  have hne : Nonempty U := not_isEmpty_iff.mp hU
  let r : ℕ := Fintype.card U
  let B := multilinearDefectFormMap μ H W p
  have hpol : ((Nat.factorial r : ℕ) : ℝ) * B f =
      ∑ I : Finset U, (-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u) :=
    multilinear_polarization B (multilinearDefectFormMap_symm μ H W p) f
  have hI_empty : B (fun _ ↦ ∑ u ∈ (∅ : Finset U), f u) = 0 := by
    have hzero : (fun _ : U ↦ ∑ u ∈ (∅ : Finset U), f u) = fun _ ↦ 0 := by
      ext u x
      simp
    rw [hzero]
    exact B.map_coord_zero (Classical.arbitrary U) rfl
  have hI_nonempty : ∀ I : Finset U, I.Nonempty →
      |(-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u)| ≤ (I.card : ℝ) ^ r * ξ := by
    intro I hIne
    have hkpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hIne)
    have hkne : (I.card : ℝ) ≠ 0 := hkpos.ne'
    let g : Ω → ℝ := fun x ↦ (I.card : ℝ)⁻¹ * ∑ u ∈ I, f u x
    have hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
      intro x
      constructor
      · refine mul_nonneg (inv_nonneg.mpr hkpos.le) ?_
        exact Finset.sum_nonneg fun u _ ↦ (hf u x).1
      · have hle : ∑ u ∈ I, f u x ≤ (I.card : ℝ) := by
          calc ∑ u ∈ I, f u x ≤ ∑ _u ∈ I, (1 : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ (hf u x).2
            _ = (I.card : ℝ) := by simp
        calc (I.card : ℝ)⁻¹ * ∑ u ∈ I, f u x ≤ (I.card : ℝ)⁻¹ * (I.card : ℝ) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hkpos.le)
          _ = 1 := inv_mul_cancel₀ hkne
    have hsmul : (fun _ : U ↦ ∑ u ∈ I, f u) =
        fun _ : U ↦ (I.card : ℝ) • g := by
      ext _ x
      simp [g, smul_eq_mul, mul_inv_cancel_left₀ hkne]
    have hhom : B (fun _ ↦ ∑ u ∈ I, f u) = (I.card : ℝ) ^ r * B (fun _ ↦ g) := by
      simp only [hsmul, B.map_smul_univ, Finset.prod_const, Finset.card_univ, smul_eq_mul,
        RingHom.id_apply]
      rfl
    have hBg : B (fun _ ↦ g) = multilinearDefectForm μ H W p (fun _ ↦ g) := rfl
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hhom, hBg, abs_mul,
      abs_of_nonneg (pow_nonneg hkpos.le r)]
    exact mul_le_mul_of_nonneg_left (hdiag g hg01) (pow_nonneg hkpos.le r)
  have hfac_pos : (0 : ℝ) < ((Nat.factorial r : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hsum_abs : ((Nat.factorial r : ℕ) : ℝ) * |B f| ≤
      ∑ I ∈ (Finset.univ : Finset (Finset U)).filter Finset.Nonempty, (I.card : ℝ) ^ r * ξ := by
    calc ((Nat.factorial r : ℕ) : ℝ) * |B f|
        = |((Nat.factorial r : ℕ) : ℝ) * B f| := by rw [abs_mul, abs_of_pos hfac_pos]
      _ = |∑ I : Finset U, (-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u)| := by rw [hpol]
      _ ≤ ∑ I : Finset U, |(-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u)| :=
            Finset.abs_sum_le_sum_abs
              (fun I : Finset U ↦ (-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u))
              Finset.univ
      _ = ∑ I ∈ (Finset.univ : Finset (Finset U)).filter Finset.Nonempty,
            |(-1 : ℝ) ^ (r - I.card) * B (fun _ ↦ ∑ u ∈ I, f u)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          by_cases hIne : I.Nonempty
          · exact (ite_eq_left_iff.mpr fun h ↦ absurd hIne h).symm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hIne,
              Finset.not_nonempty_iff_eq_empty.mp hIne, hI_empty, mul_zero, abs_zero]
      _ ≤ ∑ I ∈ Finset.univ.filter Finset.Nonempty, (I.card : ℝ) ^ r * ξ :=
            Finset.sum_le_sum fun I hI ↦ hI_nonempty I (Finset.mem_filter.mp hI).2
  have hgroup :
      (∑ I ∈ (Finset.univ : Finset (Finset U)).filter Finset.Nonempty, (I.card : ℝ) ^ r * ξ) =
        (∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * (k : ℝ) ^ r) * ξ := by
    have hmap : ∀ I ∈ (Finset.univ : Finset (Finset U)).filter Finset.Nonempty,
        I.card ∈ Finset.Icc 1 r := by
      intro I hI
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hI).2,
        Finset.card_le_univ I⟩
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset U)).filter
      Finset.Nonempty) (t := Finset.Icc 1 r) (g := Finset.card)
      (f := fun I : Finset U ↦ (I.card : ℝ) ^ r * ξ) hmap]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt_eq :
        ((Finset.univ : Finset (Finset U)).filter Finset.Nonempty).filter
            (fun I : Finset U ↦ I.card = k) =
          Finset.powersetCard k (Finset.univ : Finset U) := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.card_pos.mp (h ▸ hk1), h⟩⟩
    have hcongr :
        (∑ I ∈ ((Finset.univ : Finset (Finset U)).filter Finset.Nonempty).filter
            (fun I : Finset U ↦ I.card = k), (I.card : ℝ) ^ r * ξ) =
          ∑ _I ∈ Finset.powersetCard k (Finset.univ : Finset U), (k : ℝ) ^ r * ξ := by
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [(Finset.mem_powersetCard.mp hI).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    ring
  calc |multilinearDefectForm μ H W p f|
      = |B f| := rfl
    _ = ((Nat.factorial r : ℕ) : ℝ)⁻¹ * (((Nat.factorial r : ℕ) : ℝ) * |B f|) := by
          rw [inv_mul_cancel_left₀ hfac_pos.ne']
    _ ≤ ((Nat.factorial r : ℕ) : ℝ)⁻¹ *
          ((∑ k ∈ Finset.Icc 1 r, (Nat.choose r k : ℝ) * (k : ℝ) ^ r) * ξ) := by
          exact mul_le_mul_of_nonneg_left (hsum_abs.trans_eq hgroup) (inv_nonneg.mpr hfac_pos.le)
    _ = polarizationB r * ξ := by
          rw [polarizationB_def]
          ring

private lemma hereditaryDefect_bddAbove {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ) :
    BddAbove {d : ℝ | ∃ (f : Ω → ℝ) (_ : Measurable f) (_ : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1),
      d = |weightedHomDensityConst μ H W f -
        p ^ H.edgeFinset.card * (∫ x, f x ∂μ) ^ Fintype.card U|} := by
  let instΩ : Fintype Ω := Fintype.ofFinite Ω
  let M : ℝ := ∑ a : Ω, ∑ b : Ω, |W a b|
  have hM : ∀ a b : Ω, |W a b| ≤ M := by
    intro a b
    have ha : |W a b| ≤ ∑ b' : Ω, |W a b'| :=
      Finset.single_le_sum (fun b' _ ↦ abs_nonneg (W a b')) (Finset.mem_univ b)
    exact ha.trans (Finset.single_le_sum
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ abs_nonneg (W a' b')) (Finset.mem_univ a))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M ^ H.edgeFinset.card + |p| ^ H.edgeFinset.card, ?_⟩
  rintro d ⟨f, _, hf01, rfl⟩
  have hdens : |weightedHomDensityConst μ H W f| ≤ M ^ H.edgeFinset.card := by
    rw [weightedHomDensityConst_def, weightedHomDensity_def]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ x : U → Ω,
        |(∏ e ∈ H.edgeFinset, kernelEdgeFactor W x e) * ∏ u : U, f (x u)| ≤
          M ^ H.edgeFinset.card := by
      intro x
      rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
      have hedge : ∏ e ∈ H.edgeFinset, |kernelEdgeFactor W x e| ≤ M ^ H.edgeFinset.card := by
        calc ∏ e ∈ H.edgeFinset, |kernelEdgeFactor W x e|
            ≤ ∏ _e ∈ H.edgeFinset, M := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ ?_
              induction e using Sym2.ind with
              | _ a b =>
                rw [kernelEdgeFactor_mk]
                have hnum : |W (x a) (x b) + W (x b) (x a)| ≤ 2 * M := by
                  calc |W (x a) (x b) + W (x b) (x a)|
                      ≤ |W (x a) (x b)| + |W (x b) (x a)| := abs_add_le _ _
                    _ ≤ M + M := add_le_add (hM _ _) (hM _ _)
                    _ = 2 * M := by ring
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                linarith
          _ = M ^ H.edgeFinset.card := Finset.prod_const _
      have hvtx : ∏ u : U, |f (x u)| ≤ 1 := by
        calc ∏ u : U, |f (x u)| ≤ ∏ _u : U, (1 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ ?_
              rw [abs_of_nonneg (hf01 (x u)).1]
              exact (hf01 (x u)).2
          _ = 1 := Finset.prod_const_one
      calc (∏ e ∈ H.edgeFinset, |kernelEdgeFactor W x e|) * ∏ u : U, |f (x u)|
          ≤ M ^ H.edgeFinset.card * 1 :=
            mul_le_mul hedge hvtx (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hM0 _)
        _ = M ^ H.edgeFinset.card := mul_one _
    calc ∫ x : U → Ω, |(∏ e ∈ H.edgeFinset, kernelEdgeFactor W x e) * ∏ u : U, f (x u)|
          ∂(Measure.pi fun _ : U ↦ μ)
        ≤ ∫ _x : U → Ω, M ^ H.edgeFinset.card ∂(Measure.pi fun _ : U ↦ μ) :=
          integral_mono Integrable.of_finite.abs (integrable_const _) hpt
      _ = M ^ H.edgeFinset.card := by simp
  have hint : |∫ x, f x ∂μ| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ x, |f x| ∂μ ≤ ∫ _x : Ω, (1 : ℝ) ∂μ :=
          integral_mono Integrable.of_finite.abs (integrable_const _) fun x ↦ by
            rw [abs_of_nonneg (hf01 x).1]
            exact (hf01 x).2
      _ = 1 := by simp
  have hpow : |p ^ H.edgeFinset.card * (∫ x, f x ∂μ) ^ Fintype.card U| ≤
      |p| ^ H.edgeFinset.card := by
    rw [abs_mul, abs_pow, abs_pow]
    have hpow1 : |∫ x, f x ∂μ| ^ Fintype.card U ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) hint
    calc |p| ^ H.edgeFinset.card * |∫ x, f x ∂μ| ^ Fintype.card U
        ≤ |p| ^ H.edgeFinset.card * 1 :=
          mul_le_mul_of_nonneg_left hpow1 (pow_nonneg (abs_nonneg p) _)
      _ = |p| ^ H.edgeFinset.card := mul_one _
  exact (abs_sub _ _).trans (add_le_add hdens hpow)

private lemma abs_multilinearDefectForm_const_le_hereditaryDefect {Ω U : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    (g : Ω → ℝ) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    |multilinearDefectForm μ H W p (fun _ ↦ g)| ≤ hereditaryDefect μ H W p := by
  have heq : multilinearDefectForm μ H W p (fun _ ↦ g) =
      weightedHomDensityConst μ H W g -
        p ^ H.edgeFinset.card * (∫ x, g x ∂μ) ^ Fintype.card U := by
    rw [multilinearDefectForm_def, weightedHomDensityConst_def]
    have hfac_ne : ((Nat.factorial (Fintype.card U) : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos (Fintype.card U))).ne'
    have hsum : (∑ _σ : Equiv.Perm U, weightedHomDensity μ H W (fun _ ↦ g)) =
        ((Nat.factorial (Fintype.card U) : ℕ) : ℝ) *
          weightedHomDensity μ H W (fun _ ↦ g) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
    have hprod : (∏ _u : U, ∫ x, g x ∂μ) = (∫ x, g x ∂μ) ^ Fintype.card U := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hsum, inv_mul_cancel_left₀ hfac_ne, hprod]
  rw [heq, hereditaryDefect_def]
  exact le_csSup (hereditaryDefect_bddAbove μ H W p) ⟨g, measurable_of_finite g, hg, rfl⟩

/-- Polarization bound derived directly from a bound on `hereditaryDefect`. -/
theorem abs_multilinearDefectForm_le_of_hereditaryDefect {Ω U : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p ξ : ℝ)
    (hdef : hereditaryDefect μ H W p ≤ ξ)
    (f : U → Ω → ℝ) (hf : ∀ u x, f u x ∈ Set.Icc (0 : ℝ) 1) :
    |multilinearDefectForm μ H W p f| ≤ polarizationB (Fintype.card U) * ξ :=
  lemma_polarization μ H W p ξ
    (fun g hg ↦ (abs_multilinearDefectForm_const_le_hereditaryDefect μ H W p g hg).trans hdef)
    f hf

end PolarizationLemma

section RootedDensities

private noncomputable def splitOneEquiv {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U] (v : U) :
    (Ω × ({u : U // u ≠ v} → Ω)) ≃ᵐ (U → Ω) where
  toFun q u := if h : u = v then q.1 else q.2 ⟨u, h⟩
  invFun x := (x v, fun u ↦ x u.1)
  left_inv q := by
    ext
    · simp
    · rename_i u
      simp [u.2]
  right_inv x := by
    ext u
    dsimp only
    split_ifs with h
    · rw [h]
    · rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma measurePreserving_splitOne {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : U) :
    MeasurePreserving (splitOneEquiv (Ω := Ω) v)
      (μ.prod (Measure.pi fun _ : {u : U // u ≠ v} ↦ μ)) (Measure.pi fun _ : U ↦ μ) := by
  refine ⟨(splitOneEquiv (Ω := Ω) v).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [Measure.map_apply (splitOneEquiv (Ω := Ω) v).measurable
    (MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet)]
  have hpre : splitOneEquiv (Ω := Ω) v ⁻¹' Set.univ.pi s =
      s v ×ˢ Set.univ.pi (fun u : {u : U // u ≠ v} ↦ s u.1) := by
    ext ⟨x₀, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      splitOneEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨by simpa using h v, fun u ↦ by simpa [u.2] using h u.1⟩
    · rintro ⟨hx₀, hy⟩ u
      split_ifs with h
      · exact h ▸ hx₀
      · exact hy ⟨u, h⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ μ (s u)) (Finset.mem_univ v)]
  congr 1
  exact (Finset.prod_subtype (Finset.univ.erase v)
    (fun u ↦ by simp [Finset.mem_erase]) (fun u ↦ μ (s u))).symm

private noncomputable def splitTwoEquiv {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U] {v w : U} (hvw : v ≠ w) :
    ((Ω × Ω) × ({u : U // u ≠ v ∧ u ≠ w} → Ω)) ≃ᵐ (U → Ω) where
  toFun q u := if hv : u = v then q.1.1 else if hw : u = w then q.1.2 else q.2 ⟨u, hv, hw⟩
  invFun x := ((x v, x w), fun u ↦ x u.1)
  left_inv q := by
    ext
    · simp
    · simp [hvw.symm]
    · rename_i u
      simp [u.2.1, u.2.2]
  right_inv x := by
    ext u
    dsimp only
    split_ifs with hv hw
    · rw [hv]
    · rw [hw]
    · rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma measurePreserving_splitTwo {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {v w : U} (hvw : v ≠ w) :
    MeasurePreserving (splitTwoEquiv (Ω := Ω) hvw)
      ((μ.prod μ).prod (Measure.pi fun _ : {u : U // u ≠ v ∧ u ≠ w} ↦ μ))
      (Measure.pi fun _ : U ↦ μ) := by
  refine ⟨(splitTwoEquiv (Ω := Ω) hvw).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [Measure.map_apply (splitTwoEquiv (Ω := Ω) hvw).measurable
    (MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet)]
  have hpre : splitTwoEquiv (Ω := Ω) hvw ⁻¹' Set.univ.pi s =
      (s v ×ˢ s w) ×ˢ Set.univ.pi (fun u : {u : U // u ≠ v ∧ u ≠ w} ↦ s u.1) := by
    ext ⟨⟨x₀, y₀⟩, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      splitTwoEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨⟨by simpa using h v, by simpa [hvw.symm] using h w⟩,
        fun u ↦ by simpa [u.2.1, u.2.2] using h u.1⟩
    · rintro ⟨⟨hx₀, hy₀⟩, hz⟩ u
      split_ifs with hv hw
      · exact hv ▸ hx₀
      · exact hw ▸ hy₀
      · exact hz ⟨u, hv, hw⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ μ (s u)) (Finset.mem_univ v)]
  have hwmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase v) (fun u ↦ μ (s u)) hwmem, ← mul_assoc]
  congr 1
  exact (Finset.prod_subtype ((Finset.univ.erase v).erase w) (fun u ↦ by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm) (fun u ↦ μ (s u))).symm

private lemma weightedHomDensity_update_one {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (v : U) (f : Ω → ℝ) :
    weightedHomDensity μ H W (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) =
      ∫ x, f x * rootedOneDensity μ H W v x ∂μ := by
  let e := splitOneEquiv (Ω := Ω) v
  have hmp := measurePreserving_splitOne μ v
  rw [weightedHomDensity_def]
  have hintegrand : ∀ x : U → Ω,
      (∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge) *
          (∏ u : U, Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f u (x u)) =
        f (x v) * ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ
      (fun u ↦ Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f u (x u)) (Finset.mem_univ v),
      Function.update_self]
    have hrest :
        (∏ u ∈ Finset.univ.erase v, Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f u (x u)) = 1 :=
      Finset.prod_eq_one fun u hu ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hu), Pi.one_apply]
    rw [hrest, mul_one, mul_comm]
  simp_rw [hintegrand]
  rw [← hmp.integral_comp' (fun x : U → Ω ↦
      f (x v) * ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge),
    integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  have hf_pull :
      (∫ y : {u : U // u ≠ v} → Ω,
        f (e (x₀, y) v) * ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W (e (x₀, y)) edge
        ∂(Measure.pi fun _ : {u : U // u ≠ v} ↦ μ)) =
      f x₀ * ∫ y : {u : U // u ≠ v} → Ω,
        ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W (e (x₀, y)) edge
        ∂(Measure.pi fun _ : {u : U // u ≠ v} ↦ μ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hy : e (x₀, y) v = x₀ := by simp [e, splitOneEquiv]
    rw [hy]
  rw [hf_pull, rootedOneDensity_def]
  rfl

private lemma weightedHomDensity_update_two {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ)
    {v w : U} (hvw : v ≠ w) (f g : Ω → ℝ) :
    weightedHomDensity μ H W
        (Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) w g) =
      ∫ q : Ω × Ω, f q.1 * g q.2 * rootedTwoDensity μ H W v w q.1 q.2 ∂(μ.prod μ) := by
  let e := splitTwoEquiv (Ω := Ω) hvw
  have hmp := measurePreserving_splitTwo μ hvw
  rw [weightedHomDensity_def]
  have hintegrand : ∀ x : U → Ω,
      (∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge) *
          (∏ u : U,
            Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) w g u (x u)) =
        (f (x v) * g (x w)) * ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ
      (fun u ↦ Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) w g u (x u))
      (Finset.mem_univ v),
      Function.update_of_ne hvw, Function.update_self]
    have hwmem : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase v)
      (fun u ↦ Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) w g u (x u))
      hwmem,
      Function.update_self]
    have hrest : (∏ u ∈ (Finset.univ.erase v).erase w,
        Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) v f) w g u (x u)) = 1 :=
      Finset.prod_eq_one fun u hu ↦ by
        have hne_w : u ≠ w := Finset.ne_of_mem_erase hu
        have hne_v : u ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        rw [Function.update_of_ne hne_w, Function.update_of_ne hne_v, Pi.one_apply]
    rw [hrest, mul_one]
    ring
  simp_rw [hintegrand]
  rw [← hmp.integral_comp' (fun x : U → Ω ↦
      (f (x v) * g (x w)) * ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W x edge),
    integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  dsimp only
  have hf_pull :
      (∫ z : {u : U // u ≠ v ∧ u ≠ w} → Ω,
        (f (e (q, z) v) * g (e (q, z) w)) *
          ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W (e (q, z)) edge
        ∂(Measure.pi fun _ : {u : U // u ≠ v ∧ u ≠ w} ↦ μ)) =
      (f q.1 * g q.2) * ∫ z : {u : U // u ≠ v ∧ u ≠ w} → Ω,
        ∏ edge ∈ H.edgeFinset, kernelEdgeFactor W (e (q, z)) edge
        ∂(Measure.pi fun _ : {u : U // u ≠ v ∧ u ≠ w} ↦ μ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hv : e (q, z) v = q.1 := by simp [e, splitTwoEquiv]
    have hw : e (q, z) w = q.2 := by simp [e, splitTwoEquiv, hvw.symm]
    rw [hv, hw]
  rw [hf_pull, rootedTwoDensity_def]
  rfl

private lemma perm_inv_fiber_card_eq {U : Type*} [Fintype U] [DecidableEq U] (u₀ v : U) :
    (Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = v)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = u₀)).card := by
  refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap v u₀) ?_ ?_ ?_
  · intro σ hσ
    have hσv : σ⁻¹ u₀ = v := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv, hσv, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ heq
    exact mul_right_cancel heq
  · intro τ hτ
    have hτu : τ⁻¹ u₀ = u₀ := (Finset.mem_filter.mp hτ).2
    refine ⟨τ * Equiv.swap v u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv, hτu, Equiv.swap_apply_right]
    · simp [mul_assoc]

private lemma perm_inv_pair_fiber_card_eq {U : Type*} [Fintype U] [DecidableEq U]
    {u₀ v₀ v w : U} (huv : u₀ ≠ v₀) (hvw : v ≠ w) :
    (Finset.univ.filter (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = (v, w))).card =
      (Finset.univ.filter (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = (u₀, v₀))).card := by
  let π₁ : Equiv.Perm U := Equiv.swap v u₀
  have hπ₁v : π₁ v = u₀ := Equiv.swap_apply_left v u₀
  have hπ₁w_ne : π₁ w ≠ u₀ := by
    intro h
    exact hvw.symm (π₁.injective (h.trans hπ₁v.symm))
  let π₂ : Equiv.Perm U := Equiv.swap (π₁ w) v₀
  let π : Equiv.Perm U := π₂ * π₁
  have hπv : π v = u₀ := by
    change π₂ (π₁ v) = u₀
    rw [hπ₁v, Equiv.swap_apply_of_ne_of_ne hπ₁w_ne.symm huv]
  have hπw : π w = v₀ := by
    change π₂ (π₁ w) = v₀
    rw [Equiv.swap_apply_left]
  refine Finset.card_bij (fun σ _ ↦ σ * π⁻¹) ?_ ?_ ?_
  · intro σ hσ
    have hσvw : (σ⁻¹ u₀, σ⁻¹ v₀) = (v, w) := (Finset.mem_filter.mp hσ).2
    have hσv : σ⁻¹ u₀ = v := congrArg Prod.fst hσvw
    have hσw : σ⁻¹ v₀ = w := congrArg Prod.snd hσvw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, hσv, hσw, hπv, hπw]
  · intro σ₁ _ σ₂ _ heq
    exact mul_right_cancel heq
  · intro τ hτ
    have hτuv : (τ⁻¹ u₀, τ⁻¹ v₀) = (u₀, v₀) := (Finset.mem_filter.mp hτ).2
    have hτu : τ⁻¹ u₀ = u₀ := congrArg Prod.fst hτuv
    have hτv : τ⁻¹ v₀ = v₀ := congrArg Prod.snd hτuv
    refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [mul_assoc]⟩
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, hτu, hτv]
    have hπinv_u : π⁻¹ u₀ = v := (Equiv.symm_apply_eq π).mpr hπv.symm
    have hπinv_v : π⁻¹ v₀ = w := (Equiv.symm_apply_eq π).mpr hπw.symm
    exact Prod.ext hπinv_u hπinv_v

/-- Pairing a function `f` with the averaged one-root density `avgRootedOneDensity μ H W p`
equals `multilinearDefectForm` evaluated with `f` at `u₀` and `1` at all other vertices. -/
theorem integral_mul_avgRootedOneDensity_eq {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    (u₀ : U) (f : Ω → ℝ) :
    ∫ x, f x * avgRootedOneDensity μ H W p x ∂μ =
      multilinearDefectForm μ H W p (Function.update (fun _ ↦ 1) u₀ f) := by
  let c₁ : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = u₀)).card
  have hfac_eq : Nat.factorial (Fintype.card U) = Fintype.card U * c₁ := by
    calc Nat.factorial (Fintype.card U)
        = Fintype.card (Equiv.Perm U) := (Fintype.card_perm).symm
      _ = ∑ _σ : Equiv.Perm U, 1 := by simp
      _ = ∑ v : U, ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = v), 1 := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : Equiv.Perm U ↦ σ⁻¹ u₀) (fun _ _ ↦ Finset.mem_univ _) _
      _ = ∑ _v : U, c₁ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_const, smul_eq_mul, mul_one, perm_inv_fiber_card_eq u₀ v]
      _ = Fintype.card U * c₁ := by simp
  have hc₁_ne : (c₁ : ℝ) ≠ 0 := by
    have hmul_ne : (Fintype.card U * c₁ : ℕ) ≠ 0 := by
      rw [← hfac_eq]
      exact Nat.factorial_ne_zero _
    exact Nat.cast_ne_zero.mpr (mul_ne_zero_iff.mp hmul_ne).2
  have hlhs : (∫ x, f x * avgRootedOneDensity μ H W p x ∂μ) =
      ((Fintype.card U : ℝ))⁻¹ * (∑ v : U, ∫ x, f x * rootedOneDensity μ H W v x ∂μ) -
        p ^ H.edgeFinset.card * ∫ x, f x ∂μ := by
    simp only [avgRootedOneDensity_def, mul_sub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    have h1 : (∫ x, f x * (((Fintype.card U : ℝ))⁻¹ * ∑ v : U, rootedOneDensity μ H W v x) ∂μ) =
        ((Fintype.card U : ℝ))⁻¹ * ∑ v : U, ∫ x, f x * rootedOneDensity μ H W v x ∂μ := by
      have hrewrite :
          (fun x ↦ f x * (((Fintype.card U : ℝ))⁻¹ * ∑ v : U, rootedOneDensity μ H W v x)) =
            fun x ↦ ((Fintype.card U : ℝ))⁻¹ * ∑ v : U, f x * rootedOneDensity μ H W v x := by
        ext x
        calc f x * (((Fintype.card U : ℝ))⁻¹ * ∑ v : U, rootedOneDensity μ H W v x)
            = ((Fintype.card U : ℝ))⁻¹ * (f x * ∑ v : U, rootedOneDensity μ H W v x) := by ring
          _ = ((Fintype.card U : ℝ))⁻¹ * ∑ v : U, f x * rootedOneDensity μ H W v x := by
              rw [Finset.mul_sum]
      rw [hrewrite, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have h2 : (∫ x, f x * p ^ H.edgeFinset.card ∂μ) = p ^ H.edgeFinset.card * ∫ x, f x ∂μ := by
      have hcomm : (fun x ↦ f x * p ^ H.edgeFinset.card) = fun x ↦ p ^ H.edgeFinset.card * f x :=
        funext fun x ↦ mul_comm _ _
      rw [hcomm, integral_const_mul]
    rw [h1, h2]
  have hrhs : multilinearDefectForm μ H W p (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) =
      ((Fintype.card U : ℝ))⁻¹ * (∑ v : U, ∫ x, f x * rootedOneDensity μ H W v x ∂μ) -
        p ^ H.edgeFinset.card * ∫ x, f x ∂μ := by
    rw [multilinearDefectForm_def]
    have hprod :
        (∏ u : U, ∫ x, Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f u x ∂μ) =
          ∫ x, f x ∂μ := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun u ↦ ∫ x, Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f u x ∂μ)
        (Finset.mem_univ u₀),
        Function.update_self]
      have hrest :
          (∏ u ∈ Finset.univ.erase u₀,
            ∫ x, Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f u x ∂μ) = 1 :=
        Finset.prod_eq_one fun u hu ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          simp only [Pi.one_apply, integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [hrest, mul_one]
    have hsum :
        (∑ σ : Equiv.Perm U,
          weightedHomDensity μ H W
            (fun u ↦ Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f (σ u))) =
          (c₁ : ℝ) * ∑ v : U, ∫ x, f x * rootedOneDensity μ H W v x ∂μ := by
      have hrew : ∀ σ : Equiv.Perm U,
          weightedHomDensity μ H W
              (fun u ↦ Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f (σ u)) =
            ∫ x, f x * rootedOneDensity μ H W (σ⁻¹ u₀) x ∂μ := by
        intro σ
        rw [update_comp_perm, weightedHomDensity_update_one]
      simp_rw [hrew]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun σ : Equiv.Perm U ↦ σ⁻¹ u₀) (fun _ _ ↦ Finset.mem_univ _)
        (fun σ : Equiv.Perm U ↦ ∫ x, f x * rootedOneDensity μ H W (σ⁻¹ u₀) x ∂μ)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hfib :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = v),
            ∫ x, f x * rootedOneDensity μ H W (σ⁻¹ u₀) x ∂μ) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ σ⁻¹ u₀ = v),
            ∫ x, f x * rootedOneDensity μ H W v x ∂μ :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [hfib, Finset.sum_const, nsmul_eq_mul, perm_inv_fiber_card_eq u₀ v]
    rw [hprod, hsum, hfac_eq, Nat.cast_mul, mul_inv_rev, mul_assoc,
      mul_left_comm ((Fintype.card U : ℝ)⁻¹), inv_mul_cancel_left₀ hc₁_ne]
  exact hlhs.trans hrhs.symm

private lemma integral_mul_avgRootedTwoDensity_eq {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    {u₀ v₀ : U} (huv : u₀ ≠ v₀) (f g : Ω → ℝ) :
    ∫ q : Ω × Ω, f q.1 * g q.2 * avgRootedTwoDensity μ H W p q.1 q.2 ∂(μ.prod μ) =
      multilinearDefectForm μ H W p
        (Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g) := by
  let S : Finset (U × U) := Finset.univ.filter (fun q : U × U ↦ q.1 ≠ q.2)
  let c₂ : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = (u₀, v₀))).card
  have hScard : S.card = Fintype.card U * (Fintype.card U - 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ v : U, (∑ w : U, if v ≠ w then 1 else 0) = Fintype.card U - 1 := by
      intro v
      have hfilt : (Finset.univ.filter (fun w : U ↦ v ≠ w)) = Finset.univ.erase v := by
        ext w
        simp [Finset.mem_erase, ne_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfac_eq :
      Nat.factorial (Fintype.card U) = (Fintype.card U * (Fintype.card U - 1)) * c₂ := by
    calc Nat.factorial (Fintype.card U)
        = Fintype.card (Equiv.Perm U) := (Fintype.card_perm).symm
      _ = ∑ _σ : Equiv.Perm U, 1 := by simp
      _ = ∑ q ∈ S, ∑ _σ ∈ Finset.univ.filter
            (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = q), 1 := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
            (g := fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀)) ?_ _
          intro σ _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ huv (σ⁻¹.injective heq)⟩
      _ = ∑ _q ∈ S, c₂ := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
          rw [Finset.sum_const, smul_eq_mul, mul_one, perm_inv_pair_fiber_card_eq huv hqne]
      _ = S.card * c₂ := by simp
      _ = (Fintype.card U * (Fintype.card U - 1)) * c₂ := by rw [hScard]
  have hc₂_ne : (c₂ : ℝ) ≠ 0 := by
    have hmul_ne : ((Fintype.card U * (Fintype.card U - 1)) * c₂ : ℕ) ≠ 0 := by
      rw [← hfac_eq]
      exact Nat.factorial_ne_zero _
    exact Nat.cast_ne_zero.mpr (mul_ne_zero_iff.mp hmul_ne).2
  let denom : ℝ := ((Fintype.card U * (Fintype.card U - 1) : ℕ) : ℝ)
  have hlhs :
      (∫ q : Ω × Ω, f q.1 * g q.2 * avgRootedTwoDensity μ H W p q.1 q.2 ∂(μ.prod μ)) =
        denom⁻¹ * (∑ q ∈ S, ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
          rootedTwoDensity μ H W q.1 q.2 p'.1 p'.2 ∂(μ.prod μ)) -
          p ^ H.edgeFinset.card * ((∫ x, f x ∂μ) * ∫ y, g y ∂μ) := by
    simp only [avgRootedTwoDensity_def, mul_sub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]
    have hsum_eq : ∀ q : Ω × Ω,
        (∑ v : U, ∑ w : U, if v = w then 0 else rootedTwoDensity μ H W v w q.1 q.2) =
          ∑ r ∈ S, rootedTwoDensity μ H W r.1 r.2 q.1 q.2 := by
      intro q
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only
      by_cases hvw : v = w <;> simp [hvw]
    have h1 :
        (∫ q : Ω × Ω, f q.1 * g q.2 * (denom⁻¹ *
          ∑ v : U, ∑ w : U, if v = w then 0 else rootedTwoDensity μ H W v w q.1 q.2) ∂(μ.prod μ)) =
          denom⁻¹ * ∑ r ∈ S, ∫ q : Ω × Ω,
            f q.1 * g q.2 * rootedTwoDensity μ H W r.1 r.2 q.1 q.2 ∂(μ.prod μ) := by
      have hrew : (fun q : Ω × Ω ↦ f q.1 * g q.2 * (denom⁻¹ *
          ∑ v : U, ∑ w : U, if v = w then 0 else rootedTwoDensity μ H W v w q.1 q.2)) =
          fun q : Ω × Ω ↦ denom⁻¹ * ∑ r ∈ S,
            f q.1 * g q.2 * rootedTwoDensity μ H W r.1 r.2 q.1 q.2 := by
        ext q
        rw [hsum_eq q]
        calc f q.1 * g q.2 * (denom⁻¹ * ∑ r ∈ S, rootedTwoDensity μ H W r.1 r.2 q.1 q.2)
            = denom⁻¹ * (f q.1 * g q.2 * ∑ r ∈ S, rootedTwoDensity μ H W r.1 r.2 q.1 q.2) := by
              ring
          _ = denom⁻¹ * ∑ r ∈ S, f q.1 * g q.2 * rootedTwoDensity μ H W r.1 r.2 q.1 q.2 := by
              rw [Finset.mul_sum]
      rw [hrew, integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have h2 : (∫ q : Ω × Ω, f q.1 * g q.2 * p ^ H.edgeFinset.card ∂(μ.prod μ)) =
        p ^ H.edgeFinset.card * ((∫ x, f x ∂μ) * ∫ y, g y ∂μ) := by
      have hcomm : (fun q : Ω × Ω ↦ f q.1 * g q.2 * p ^ H.edgeFinset.card) =
          fun q : Ω × Ω ↦ p ^ H.edgeFinset.card * (f q.1 * g q.2) :=
        funext fun q ↦ mul_comm _ _
      rw [hcomm, integral_const_mul, integral_prod_mul f g]
    rw [h1, h2]
  have hrhs :
      multilinearDefectForm μ H W p
          (Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g) =
        denom⁻¹ * (∑ q ∈ S, ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
          rootedTwoDensity μ H W q.1 q.2 p'.1 p'.2 ∂(μ.prod μ)) -
          p ^ H.edgeFinset.card * ((∫ x, f x ∂μ) * ∫ y, g y ∂μ) := by
    rw [multilinearDefectForm_def]
    have hprod :
        (∏ u : U,
          ∫ x, Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g u x ∂μ) =
          (∫ x, f x ∂μ) * ∫ y, g y ∂μ := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun u ↦
          ∫ x, Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g u x ∂μ)
        (Finset.mem_univ u₀),
        Function.update_of_ne huv, Function.update_self]
      have hvmem : v₀ ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase u₀)
        (fun u ↦
          ∫ x, Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g u x ∂μ)
        hvmem,
        Function.update_self]
      have hrest : (∏ u ∈ (Finset.univ.erase u₀).erase v₀,
          ∫ x, Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g u x ∂μ) =
          1 :=
        Finset.prod_eq_one fun u hu ↦ by
          have hne_v : u ≠ v₀ := Finset.ne_of_mem_erase hu
          have hne_u : u ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
          rw [Function.update_of_ne hne_v, Function.update_of_ne hne_u]
          simp only [Pi.one_apply, integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [hrest, mul_one]
    have hsum :
        (∑ σ : Equiv.Perm U, weightedHomDensity μ H W
          (fun u ↦
            Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g (σ u))) =
          (c₂ : ℝ) * ∑ q ∈ S, ∫ p' : Ω × Ω,
            f p'.1 * g p'.2 * rootedTwoDensity μ H W q.1 q.2 p'.1 p'.2 ∂(μ.prod μ) := by
      have hrew : ∀ σ : Equiv.Perm U,
          weightedHomDensity μ H W
              (fun u ↦
                Function.update (Function.update (fun _ : U ↦ (1 : Ω → ℝ)) u₀ f) v₀ g (σ u)) =
            ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
              rootedTwoDensity μ H W (σ⁻¹ u₀) (σ⁻¹ v₀) p'.1 p'.2 ∂(μ.prod μ) := by
        intro σ
        rw [update_comp_perm, update_comp_perm]
        have hσ_ne : σ⁻¹ u₀ ≠ σ⁻¹ v₀ := fun h ↦ huv (σ⁻¹.injective h)
        rw [weightedHomDensity_update_two μ H W hσ_ne f g]
      simp_rw [hrew]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
        (g := fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀))
        (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ huv (σ⁻¹.injective h)⟩)
        (fun σ : Equiv.Perm U ↦ ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
          rootedTwoDensity μ H W (σ⁻¹ u₀) (σ⁻¹ v₀) p'.1 p'.2 ∂(μ.prod μ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hfib :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = q),
            ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
              rootedTwoDensity μ H W (σ⁻¹ u₀) (σ⁻¹ v₀) p'.1 p'.2 ∂(μ.prod μ)) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm U ↦ (σ⁻¹ u₀, σ⁻¹ v₀) = q),
            ∫ p' : Ω × Ω, f p'.1 * g p'.2 *
              rootedTwoDensity μ H W q.1 q.2 p'.1 p'.2 ∂(μ.prod μ) :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          have hpair : (σ⁻¹ u₀, σ⁻¹ v₀) = q := (Finset.mem_filter.mp hσ).2
          have h1 : σ⁻¹ u₀ = q.1 := congrArg Prod.fst hpair
          have h2 : σ⁻¹ v₀ = q.2 := congrArg Prod.snd hpair
          rw [h1, h2]
      rw [hfib, Finset.sum_const, nsmul_eq_mul, perm_inv_pair_fiber_card_eq huv hqne]
    rw [hprod, hsum, hfac_eq, Nat.cast_mul, mul_inv_rev, mul_assoc, mul_left_comm denom⁻¹,
      inv_mul_cancel_left₀ hc₂_ne]
  exact hlhs.trans hrhs.symm

/-- Rectangular integral of the averaged two-root density `avgRootedTwoDensity μ H W p` over
`A × B` equals `multilinearDefectForm` evaluated with indicators `1_A`, `1_B` at distinct
vertices `u₀ ≠ v₀` and `1` elsewhere. -/
theorem kernelRectIntegral_avgRootedTwoDensity_eq {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (W : Ω → Ω → ℝ) (p : ℝ)
    {u₀ v₀ : U} (huv : u₀ ≠ v₀) (A B : Set Ω) :
    kernelRectIntegral μ (avgRootedTwoDensity μ H W p) A B =
      multilinearDefectForm μ H W p
        (Function.update (Function.update (fun _ ↦ 1) u₀ (A.indicator 1)) v₀ (B.indicator 1)) := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB : MeasurableSet B := (Set.toFinite B).measurableSet
  rw [kernelRectIntegral_def, ← integral_indicator (hA.prod hB),
    ← integral_mul_avgRootedTwoDensity_eq μ H W p huv (A.indicator 1) (B.indicator 1)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;> simp [h1, h2, Set.mem_prod]

/-- Averaged one- and two-root density bounds from the hereditary defect:
`‖R_H‖_1 ≤ 2 b_r ξ` and `‖M_H‖_□ ≤ b_r ξ` whenever `def_{H,p}(W) ≤ ξ`. -/
theorem corollary_rooted {Ω U : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype U] [DecidableEq U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    (W : Ω → Ω → ℝ) (p ξ : ℝ) (hdef : hereditaryDefect μ H W p ≤ ξ) :
    (∫ x, |avgRootedOneDensity μ H W p x| ∂μ ≤ 2 * polarizationB (Fintype.card U) * ξ) ∧
      kernelCutNorm μ (avgRootedTwoDensity μ H W p) ≤ polarizationB (Fintype.card U) * ξ := by
  obtain ⟨e, he⟩ := hH
  rcases e with ⟨u₀, v₀⟩
  rw [SimpleGraph.mem_edgeFinset] at he
  have huv : u₀ ≠ v₀ := H.ne_of_adj he
  have hξ : 0 ≤ ξ := by
    have h0 : (0 : ℝ) ≤ |multilinearDefectForm μ H W p (fun _ ↦ 0)| := abs_nonneg _
    exact h0.trans ((abs_multilinearDefectForm_const_le_hereditaryDefect μ H W p (fun _ ↦ 0)
      fun _ ↦ by norm_num).trans hdef)
  have hBξ : 0 ≤ polarizationB (Fintype.card U) * ξ :=
    mul_nonneg (polarizationB_nonneg (Fintype.card U)) hξ
  have h01_const : ∀ x : Ω, (1 : Ω → ℝ) x ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by norm_num
  constructor
  · let R : Ω → ℝ := avgRootedOneDensity μ H W p
    let fPos : Ω → ℝ := fun x ↦ if 0 ≤ R x then 1 else 0
    let fNeg : Ω → ℝ := fun x ↦ if R x < 0 then 1 else 0
    have hfPos01 : ∀ x, fPos x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [fPos]
      split_ifs <;> norm_num
    have hfNeg01 : ∀ x, fNeg x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      dsimp only [fNeg]
      split_ifs <;> norm_num
    have hpos_bd : |∫ x, fPos x * R x ∂μ| ≤ polarizationB (Fintype.card U) * ξ := by
      rw [integral_mul_avgRootedOneDensity_eq μ H W p u₀ fPos]
      refine abs_multilinearDefectForm_le_of_hereditaryDefect μ H W p ξ hdef _ fun u x ↦ ?_
      by_cases hu : u = u₀
      · subst hu; simpa using hfPos01 x
      · simp [hu]
    have hneg_bd : |∫ x, fNeg x * R x ∂μ| ≤ polarizationB (Fintype.card U) * ξ := by
      rw [integral_mul_avgRootedOneDensity_eq μ H W p u₀ fNeg]
      refine abs_multilinearDefectForm_le_of_hereditaryDefect μ H W p ξ hdef _ fun u x ↦ ?_
      by_cases hu : u = u₀
      · subst hu; simpa using hfNeg01 x
      · simp [hu]
    have habs_eq : (fun x ↦ |R x|) = fun x ↦ fPos x * R x - fNeg x * R x := by
      ext x
      by_cases h : 0 ≤ R x
      · have hnot : ¬ R x < 0 := not_lt_of_ge h
        simp [fPos, fNeg, h, hnot, abs_of_nonneg h]
      · have hlt : R x < 0 := lt_of_not_ge h
        simp [fPos, fNeg, h, hlt, abs_of_neg hlt]
    calc ∫ x, |R x| ∂μ
        = ∫ x, (fPos x * R x - fNeg x * R x) ∂μ := by rw [habs_eq]
      _ = (∫ x, fPos x * R x ∂μ) - (∫ x, fNeg x * R x ∂μ) :=
            integral_sub Integrable.of_finite Integrable.of_finite
      _ ≤ |∫ x, fPos x * R x ∂μ| + |∫ x, fNeg x * R x ∂μ| := by
            linarith [le_abs_self (∫ x, fPos x * R x ∂μ), neg_le_abs (∫ x, fNeg x * R x ∂μ)]
      _ ≤ polarizationB (Fintype.card U) * ξ + polarizationB (Fintype.card U) * ξ :=
            add_le_add hpos_bd hneg_bd
      _ = 2 * polarizationB (Fintype.card U) * ξ := by ring
  · rw [kernelCutNorm_def]
    refine Real.iSup_le (fun A ↦ Real.iSup_le (fun _ ↦ Real.iSup_le (fun B ↦
      Real.iSup_le (fun _ ↦ ?_) hBξ) hBξ) hBξ) hBξ
    rw [kernelRectIntegral_avgRootedTwoDensity_eq μ H W p huv A B]
    refine abs_multilinearDefectForm_le_of_hereditaryDefect μ H W p ξ hdef _ fun u x ↦ ?_
    by_cases hu_v : u = v₀
    · subst hu_v
      rw [Function.update_self]
      by_cases hx : x ∈ B <;> simp [hx]
    · rw [Function.update_of_ne hu_v]
      by_cases hu_u : u = u₀
      · subst hu_u
        rw [Function.update_self]
        by_cases hx : x ∈ A <;> simp [hx]
      · rw [Function.update_of_ne hu_u]
        exact h01_const x

end RootedDensities

end Papers.arxiv_2610_39317

end
