module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.CubeOrientation

/-!
# Permutation Symmetrization and Suffix Averaging (`arXiv:2608.06363v1`)

Formalization of the permutation-symmetrized agnostic one-inclusion-graph prediction score
`symmLooScore` (`\eqref{eq:symmetric-loo}`) and the suffix-averaged randomized predictor
`suffixAvgPred` (`\eqref{eq:suffix-average}`, `\eqref{eq:risk-target}`) from Sections 3.1–3.2 of
*An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.symmLooScore`, `Papers.arxiv_2608_06363.symmLooScore_def`,
  `Papers.arxiv_2608_06363.symmLooScore_mem_Icc`,
  `Papers.arxiv_2608_06363.symmLooScore_comp_equiv`,
  `Papers.arxiv_2608_06363.measurable_uncurry_symmLooScore`: permutation-symmetrized leave-one-out
  score, `[-1, 1]` range bound, permutation invariance in the sample, and joint measurability.
- `Papers.arxiv_2608_06363.symmLooScore_sum_half_abs_le`: symmetrized leave-one-out empirical
  error bound (`\eqref{eq:symmetric-loo}`).
- `Papers.arxiv_2608_06363.suffixPrefix`, `Papers.arxiv_2608_06363.suffixAvgPred`,
  `Papers.arxiv_2608_06363.suffixAvgPred_def`,
  `Papers.arxiv_2608_06363.suffixAvgPred_mem_Icc`,
  `Papers.arxiv_2608_06363.measurable_uncurry_suffixAvgPred`,
  `Papers.arxiv_2608_06363.scoreRisk_suffixAvgPred_sub`: suffix-averaged randomized score
  predictor over training prefixes $t = k, \ldots, 2k - 1$, `[-1, 1]` range bound, joint
  measurability, and linearity identity (`\eqref{eq:risk-target}`).

## Source correspondence

Corresponds to Sections 3.1–3.2 (`\eqref{eq:symmetric-loo}`, `\eqref{eq:suffix-average}`,
`\eqref{eq:risk-target}`, lines 669–725) of `main.tex`
(`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Permutation-Symmetrized Leave-One-Out Score -/

section SymmetrizedLOO

/-- Permutation-symmetrized leave-one-out prediction score $q(x; S) \in [-1, 1]$: appends query
point $x$ at the last index of $S : \mathrm{Fin}\,t \to \mathcal{X} \times \mathbb{Z}^\times$,
averages the deterministic leave-one-out prediction of `cubeLooPred` over all $(t + 1)!$
permutations of the resulting $(t + 1)$-tuple while hiding the label at the query coordinate. -/
def symmLooScore {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (S : Fin t → 𝒳 × ℤˣ) (x : 𝒳) : ℝ :=
  let xAug : Fin (t + 1) → 𝒳 := Fin.snoc (fun i ↦ (S i).1) x
  let yAug : Fin (t + 1) → ℤˣ := Fin.snoc (fun i ↦ (S i).2) 1
  ((Fintype.card (Equiv.Perm (Fin (t + 1))) : ℝ))⁻¹ *
    ∑ ρ : Equiv.Perm (Fin (t + 1)),
      ((cubeLooPred d (traceClass ℋ (xAug ∘ ρ)) (ρ.symm (Fin.last t)) (yAug ∘ ρ) : ℤ) : ℝ)

/-- Definitional expansion of `symmLooScore`. -/
lemma symmLooScore_def {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (S : Fin t → 𝒳 × ℤˣ) (x : 𝒳) :
    symmLooScore d ℋ S x =
      ((Fintype.card (Equiv.Perm (Fin (t + 1))) : ℝ))⁻¹ *
        ∑ ρ : Equiv.Perm (Fin (t + 1)),
          ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
            (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ) : ℤ) : ℝ) := by rfl

/-- `symmLooScore d ℋ S x` always lies in `[-1, 1]`. -/
theorem symmLooScore_mem_Icc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (S : Fin t → 𝒳 × ℤˣ) (x : 𝒳) :
    symmLooScore d ℋ S x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [symmLooScore_def]
  set N : ℝ := (Fintype.card (Equiv.Perm (Fin (t + 1))) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ ρ : Equiv.Perm (Fin (t + 1)),
      ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
        (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ) : ℤ) : ℝ) ∈
        Set.Icc (-1 : ℝ) 1 := fun ρ ↦ by
    rcases Int.units_eq_one_or
      (cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
        (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ)) with h | h <;> simp [h]
  have hsum_lo : -N ≤ ∑ ρ : Equiv.Perm (Fin (t + 1)),
      ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
        (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ) : ℤ) : ℝ) := by
    calc
      -N = ∑ _ρ : Equiv.Perm (Fin (t + 1)), (-1 : ℝ) := by simp [N]
      _ ≤ _ := Finset.sum_le_sum fun ρ _ ↦ (hterm ρ).1
  have hsum_hi : ∑ ρ : Equiv.Perm (Fin (t + 1)),
      ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
        (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ) : ℤ) : ℝ) ≤ N := by
    calc
      _ ≤ ∑ _ρ : Equiv.Perm (Fin (t + 1)), (1 : ℝ) :=
          Finset.sum_le_sum fun ρ _ ↦ (hterm ρ).2
      _ = N := by simp [N]
  constructor
  · rw [show (-1 : ℝ) = N⁻¹ * (-N) by field_simp [hN_pos.ne']]
    exact mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hN_pos.le)
  · rw [inv_mul_le_iff₀ hN_pos]
    linarith

private def snocPerm {t : ℕ} (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin (t + 1)) where
  toFun := Fin.lastCases (Fin.last t) (fun i ↦ Fin.castSucc (σ i))
  invFun := Fin.lastCases (Fin.last t) (fun i ↦ Fin.castSucc (σ.symm i))
  left_inv j := by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv j := by
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

private lemma snocPerm_symm_last {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    (snocPerm σ).symm (Fin.last t) = Fin.last t := by
  simp [snocPerm]

private lemma snoc_comp_snocPerm {α : Type*} {t : ℕ} (u : Fin t → α) (a : α)
    (σ : Equiv.Perm (Fin t)) :
    Fin.snoc u a ∘ snocPerm σ = Fin.snoc (u ∘ σ) a := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [snocPerm]
  | cast i => simp [snocPerm]

/-- `symmLooScore` is invariant under permuting the observations of `S`. -/
theorem symmLooScore_comp_equiv {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {t : ℕ}
    (S : Fin t → 𝒳 × ℤˣ) (σ : Equiv.Perm (Fin t)) (x : 𝒳) :
    symmLooScore d ℋ (S ∘ σ) x = symmLooScore d ℋ S x := by
  rw [symmLooScore_def, symmLooScore_def]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft (snocPerm σ))
    (fun ρ : Equiv.Perm (Fin (t + 1)) ↦
      ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (S i).1) x ∘ ρ))
        (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (S i).2) 1 ∘ ρ) : ℤ) : ℝ))]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Function.comp_apply]
  set τ : Equiv.Perm (Fin (t + 1)) := Equiv.mulLeft (snocPerm σ) ρ
  have hx : Fin.snoc (fun i ↦ (S (σ i)).1) x ∘ ρ =
      Fin.snoc (fun i ↦ (S i).1) x ∘ τ := by
    have h1 : Fin.snoc (fun i ↦ (S (σ i)).1) x =
        Fin.snoc (fun i ↦ (S i).1) x ∘ snocPerm σ :=
      (snoc_comp_snocPerm (fun i ↦ (S i).1) x σ).symm
    rw [h1, Function.comp_assoc]
    rfl
  have hy : Fin.snoc (fun i ↦ (S (σ i)).2) 1 ∘ ρ =
      Fin.snoc (fun i ↦ (S i).2) 1 ∘ τ := by
    have h1 : Fin.snoc (fun i ↦ (S (σ i)).2) 1 =
        Fin.snoc (fun i ↦ (S i).2) 1 ∘ snocPerm σ :=
      (snoc_comp_snocPerm (fun i ↦ (S i).2) 1 σ).symm
    rw [h1, Function.comp_assoc]
    rfl
  have hidx : τ.symm (Fin.last t) = ρ.symm (Fin.last t) := by
    rw [Equiv.symm_apply_eq]
    change Fin.last t = snocPerm σ (ρ (ρ.symm (Fin.last t)))
    simp [snocPerm]
  rw [hx, hy, hidx]

private lemma measurable_of_traceClass_and_fin {Ω : Type*} [MeasurableSpace Ω]
    {𝒳 : Type*} [MeasurableSpace 𝒳] {ℋ : Set (𝒳 → ℤˣ)}
    (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {m t : ℕ} {xMap : Ω → (Fin m → 𝒳)} (hx_meas : Measurable xMap)
    {yMap : Ω → (Fin t → ℤˣ)} (hy_meas : Measurable yMap)
    (g : Finset (Fin m → ℤˣ) → (Fin t → ℤˣ) → ℝ) :
    Measurable (fun ω ↦ g (traceClass ℋ (xMap ω)) (yMap ω)) := by
  classical
  have hsum : (fun ω ↦ g (traceClass ℋ (xMap ω)) (yMap ω)) = fun ω ↦
      ∑ F : Finset (Fin m → ℤˣ), ∑ y₀ : Fin t → ℤˣ,
        if traceClass ℋ (xMap ω) = F ∧ yMap ω = y₀ then g F y₀ else 0 := by
    ext ω
    rw [Finset.sum_eq_single (traceClass ℋ (xMap ω))]
    · rw [Finset.sum_eq_single (yMap ω)]
      · simp
      · intro y₀ _ hy₀
        simp [Ne.symm hy₀]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro F _ hF
      refine Finset.sum_eq_zero fun y₀ _ ↦ ?_
      simp [Ne.symm hF]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun F _ ↦
    Finset.measurable_sum Finset.univ fun y₀ _ ↦ ?_
  have hsetF : MeasurableSet {ω | traceClass ℋ (xMap ω) = F} :=
    hx_meas (htr.measurableSet_traceClass_eq hℋ_meas F)
  have hsetY : MeasurableSet {ω | yMap ω = y₀} := by
    have heq : {ω | yMap ω = y₀} = ⋂ i : Fin t, {ω | yMap ω i = y₀ i} := by
      ext ω
      simp [funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm : Measurable (fun ω ↦ yMap ω i) := (measurable_pi_apply i).comp hy_meas
    have hsing : MeasurableSet ({y₀ i} : Set ℤˣ) :=
      ⟨{(y₀ i : ℤ)}, .of_discrete, by ext y; simp [Units.ext_iff]⟩
    exact hm hsing
  exact Measurable.ite (hsetF.inter hsetY) measurable_const measurable_const

/-- Under `HasCountableTrace ℋ` and hypothesis measurability, `symmLooScore d ℋ` is jointly
measurable in `(S, x)`. -/
theorem measurable_uncurry_symmLooScore {𝒳 : Type*} [MeasurableSpace 𝒳] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (t : ℕ) :
    Measurable (Function.uncurry (symmLooScore d ℋ (t := t))) := by
  have heq : Function.uncurry (symmLooScore d ℋ (t := t)) = fun p : (Fin t → 𝒳 × ℤˣ) × 𝒳 ↦
      ((Fintype.card (Equiv.Perm (Fin (t + 1))) : ℝ))⁻¹ *
        ∑ ρ : Equiv.Perm (Fin (t + 1)),
          ((cubeLooPred d (traceClass ℋ (Fin.snoc (fun i ↦ (p.1 i).1) p.2 ∘ ρ))
            (ρ.symm (Fin.last t)) (Fin.snoc (fun i ↦ (p.1 i).2) 1 ∘ ρ) : ℤ) : ℝ) := by
    ext ⟨S, x⟩
    rfl
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun ρ _ ↦ ?_)
  have hx_meas : Measurable (fun p : (Fin t → 𝒳 × ℤˣ) × 𝒳 ↦
      Fin.snoc (α := fun _ ↦ 𝒳) (fun i ↦ (p.1 i).1) p.2 ∘ ρ) := by
    rw [measurable_pi_iff]
    intro j
    change Measurable (fun p : (Fin t → 𝒳 × ℤˣ) × 𝒳 ↦
      Fin.snoc (α := fun _ ↦ 𝒳) (fun i ↦ (p.1 i).1) p.2 (ρ j))
    induction (ρ j) using Fin.lastCases with
    | last =>
      simpa using measurable_snd
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hy_meas : Measurable (fun p : (Fin t → 𝒳 × ℤˣ) × 𝒳 ↦ fun i : Fin t ↦ (p.1 i).2) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  exact measurable_of_traceClass_and_fin hℋ_meas htr hx_meas hy_meas
    (fun F y₀ ↦ ((cubeLooPred d F (ρ.symm (Fin.last t)) (Fin.snoc y₀ 1 ∘ ρ) : ℤ) : ℝ))

private def insertAtEquiv {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) :=
  Equiv.ofBijective (Fin.lastCases i i.succAbove)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab.symm (Fin.succAbove_ne i j)
      | cast k =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact absurd hab (Fin.succAbove_ne i k)
        | cast j =>
          simp only [Fin.lastCases_castSucc] at hab
          exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab), rfl⟩)

private lemma insertAtEquiv_last {m : ℕ} (i : Fin (m + 1)) :
    insertAtEquiv i (Fin.last m) = i := by
  simp [insertAtEquiv]

private lemma insertAtEquiv_symm_self {m : ℕ} (i : Fin (m + 1)) :
    (insertAtEquiv i).symm i = Fin.last m :=
  (insertAtEquiv i).symm_apply_eq.mpr (insertAtEquiv_last i).symm

private lemma insertAtEquiv_castSucc {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    insertAtEquiv i (Fin.castSucc j) = i.succAbove j := by
  simp [insertAtEquiv]

private lemma snoc_succAbove_eq_comp_insertAtEquiv {α : Type*} {m : ℕ}
    (u : Fin (m + 1) → α) (i : Fin (m + 1)) :
    Fin.snoc (u ∘ i.succAbove) (u i) = u ∘ insertAtEquiv i := by
  ext r
  induction r using Fin.lastCases with
  | last => simp [insertAtEquiv_last]
  | cast j => simp [insertAtEquiv_castSucc]

private lemma snoc_succAbove_dummy_ne {m : ℕ} (y : Fin (m + 1) → ℤˣ) (i : Fin (m + 1))
    {r : Fin (m + 1)} (hr : r ≠ Fin.last m) :
    Fin.snoc (α := fun _ ↦ ℤˣ) (y ∘ i.succAbove) 1 r = (y ∘ insertAtEquiv i) r := by
  induction r using Fin.lastCases with
  | last => exact absurd rfl hr
  | cast j => simp [insertAtEquiv_castSucc]

/-- **Symmetrized leave-one-out empirical risk bound (`\eqref{eq:symmetric-loo}`)**: for any
nonempty binary class `ℋ` with `HasBinaryVCDimLe ℋ d` (`1 ≤ d`) and any sample
`S : Fin (m + 1) → 𝒳 × ℤˣ`, the average half-$\ell_1$ leave-one-out error of `symmLooScore` is
bounded by $\widehat{L}_S^* + 120\sqrt{d\widehat{L}_S^*/(m+1)} + 7202 d/(m+1)$. -/
theorem symmLooScore_sum_half_abs_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d m : ℕ} (hd : 1 ≤ d) (hvc : HasBinaryVCDimLe ℋ d) (S : Fin (m + 1) → 𝒳 × ℤˣ) :
    (1 / (2 * ((m + 1 : ℕ) : ℝ))) *
        ∑ i : Fin (m + 1),
          |symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 - (((S i).2 : ℤ) : ℝ)| ≤
      empMinBinaryRisk ℋ S +
        120 * √((d : ℝ) * empMinBinaryRisk ℋ S / (m + 1)) +
        7202 * (d : ℝ) / (m + 1) := by
  classical
  let M : ℝ := ((m + 1 : ℕ) : ℝ)
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin (m + 1))) : ℝ)
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hscore_eq : ∀ i : Fin (m + 1),
      symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 =
        N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
          ((cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
            (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) : ℤ) : ℝ) := by
    intro i
    rw [symmLooScore_def]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft (insertAtEquiv i))
      (fun ρ : Equiv.Perm (Fin (m + 1)) ↦
        ((cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ ρ))
          (ρ.symm i) ((fun r ↦ (S r).2) ∘ ρ) : ℤ) : ℝ))]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [Function.comp_apply]
    set τ : Equiv.Perm (Fin (m + 1)) := Equiv.mulLeft (insertAtEquiv i) ρ
    have hx : Fin.snoc (fun j ↦ (S (i.succAbove j)).1) (S i).1 ∘ ρ =
        (fun r ↦ (S r).1) ∘ τ := by
      have h1 : Fin.snoc (fun j ↦ (S (i.succAbove j)).1) (S i).1 =
          (fun r ↦ (S r).1) ∘ insertAtEquiv i :=
        snoc_succAbove_eq_comp_insertAtEquiv (fun r ↦ (S r).1) i
      rw [h1, Function.comp_assoc]
      rfl
    have hidx : τ.symm i = ρ.symm (Fin.last m) := by
      rw [Equiv.symm_apply_eq]
      change i = insertAtEquiv i (ρ (ρ.symm (Fin.last m)))
      simp [insertAtEquiv_last]
    have hy : ∀ q : Fin (m + 1), q ≠ ρ.symm (Fin.last m) →
        (Fin.snoc (fun j ↦ (S (i.succAbove j)).2) 1 ∘ ρ) q =
          ((fun r ↦ (S r).2) ∘ τ) q := by
      intro q hq
      have hρq : ρ q ≠ Fin.last m := fun h ↦ hq (by rw [← h, Equiv.symm_apply_apply])
      simp only [Function.comp_apply]
      exact snoc_succAbove_dummy_ne (fun r ↦ (S r).2) i hρq
    rw [hx, ← hidx, cubeLooPred_congr_ne d _ (τ.symm i) (fun q hq ↦ hy q (hidx ▸ hq))]
  have hhalf_eq : ∀ i : Fin (m + 1),
      |symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 - (((S i).2 : ℤ) : ℝ)| / 2 =
        N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
          (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
              (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) := by
    intro i
    calc
      |symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 - (((S i).2 : ℤ) : ℝ)| / 2
          = (1 - symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 * (((S i).2 : ℤ) : ℝ)) / 2 :=
        half_abs_sub_unitsInt_eq (symmLooScore_mem_Icc d ℋ _ _) (S i).2
      _ = (N⁻¹ * ∑ _τ : Equiv.Perm (Fin (m + 1)), (1 : ℝ) -
            N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
              ((cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
                (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) : ℤ) : ℝ) * (((S i).2 : ℤ) : ℝ)) / 2 := by
        rw [hscore_eq i, mul_assoc, Finset.sum_mul]
        simp [N, hN_pos.ne']
      _ = N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
            (1 - ((cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
              (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) : ℤ) : ℝ) * (((S i).2 : ℤ) : ℝ)) / 2 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      _ = N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
            (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
                (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun τ _ ↦ ite_ne_unitsInt_eq.symm
  have hperm_bound : ∀ τ : Equiv.Perm (Fin (m + 1)),
      M⁻¹ * ∑ i : Fin (m + 1),
        (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
            (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) ≤
        empMinBinaryRisk ℋ S +
          120 * √((d : ℝ) * empMinBinaryRisk ℋ S / M) +
          7202 * (d : ℝ) / M := by
    intro τ
    have hsum_j : ∑ i : Fin (m + 1),
        (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
            (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) =
        (#(Finset.univ.filter fun j : Fin (m + 1) ↦
          cubeLooPred d (traceClass ℋ fun r ↦ ((S ∘ τ) r).1) j
            (fun r ↦ ((S ∘ τ) r).2) ≠ ((S ∘ τ) j).2) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine (Equiv.sum_comp τ _).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply, Function.comp_apply, Function.comp_def]
      split_ifs <;> simp
    rw [hsum_j]
    have hloo := looEmpRisk_traceClass_le hℋ hd (by omega : 1 ≤ m + 1) hvc (S ∘ τ)
    rw [empMinBinaryRisk_comp_equiv] at hloo
    exact hloo
  have hM_cast : M = (m : ℝ) + 1 := by dsimp only [M]; push_cast; ring
  calc
    (1 / (2 * M)) * ∑ i : Fin (m + 1),
        |symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 - (((S i).2 : ℤ) : ℝ)|
        = M⁻¹ * ∑ i : Fin (m + 1),
            |symmLooScore d ℋ (S ∘ i.succAbove) (S i).1 - (((S i).2 : ℤ) : ℝ)| / 2 := by
          rw [← Finset.sum_div, ← mul_div_assoc]
          ring
    _ = M⁻¹ * ∑ i : Fin (m + 1), N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
          (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
              (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) := by
          simp_rw [hhalf_eq]
    _ = N⁻¹ * ∑ τ : Equiv.Perm (Fin (m + 1)),
          M⁻¹ * ∑ i : Fin (m + 1),
            (if cubeLooPred d (traceClass ℋ ((fun r ↦ (S r).1) ∘ τ))
                (τ.symm i) ((fun r ↦ (S r).2) ∘ τ) ≠ (S i).2 then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          ring
    _ ≤ N⁻¹ * ∑ _τ : Equiv.Perm (Fin (m + 1)),
          (empMinBinaryRisk ℋ S +
            120 * √((d : ℝ) * empMinBinaryRisk ℋ S / M) +
            7202 * (d : ℝ) / M) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ hperm_bound τ)
            (inv_nonneg.mpr hN_pos.le)
    _ = empMinBinaryRisk ℋ S +
          120 * √((d : ℝ) * empMinBinaryRisk ℋ S / (m + 1)) +
          7202 * (d : ℝ) / (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ hN_pos.ne', hM_cast]

end SymmetrizedLOO

/-! ### 2. Suffix-Averaged Randomized Score Predictor -/

section SuffixAveraging

/-- Index embedding from `Fin (k + r.1)` into `Fin (2 * k - 1)` for `r : Fin k`. -/
def suffixPrefixIdx {k : ℕ} (r : Fin k) (i : Fin (k + r.1)) : Fin (2 * k - 1) :=
  ⟨i.1, by have := r.isLt; omega⟩

/-- Definitional expansion of `suffixPrefixIdx`. -/
lemma suffixPrefixIdx_def {k : ℕ} (r : Fin k) (i : Fin (k + r.1)) :
    suffixPrefixIdx r i = ⟨i.1, by have := r.isLt; omega⟩ := by rfl

/-- Prefix of length `k + r.1` (`r : Fin k`) extracted from a sample of length `2 * k - 1`. -/
def suffixPrefix {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) : Fin (k + r.1) → 𝒳 × ℤˣ :=
  fun i ↦ S (suffixPrefixIdx r i)

/-- Definitional expansion of `suffixPrefix`. -/
lemma suffixPrefix_def {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) :
    suffixPrefix r S = fun i ↦ S (suffixPrefixIdx r i) := by rfl

/-- Pointwise evaluation of `suffixPrefix`. -/
@[simp]
theorem suffixPrefix_apply {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) (i : Fin (k + r.1)) :
    suffixPrefix r S i = S (suffixPrefixIdx r i) := by rfl

/-- Suffix-averaged randomized predictor score (`\eqref{eq:suffix-average}`): averages
`symmLooScore d ℋ` trained on prefixes of lengths $t = k, k + 1, \ldots, 2k - 1$ of a sample
$S : \mathrm{Fin}\,(2k - 1) \to \mathcal{X} \times \mathbb{Z}^\times$. -/
def suffixAvgPred {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) (k : ℕ)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) (x : 𝒳) : ℝ :=
  (k : ℝ)⁻¹ * ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x

/-- Definitional expansion of `suffixAvgPred`. -/
lemma suffixAvgPred_def {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) (k : ℕ)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) (x : 𝒳) :
    suffixAvgPred d ℋ k S x =
      (k : ℝ)⁻¹ * ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x := by rfl

/-- For `1 ≤ k`, `suffixAvgPred d ℋ k S x` lies in `[-1, 1]`. -/
theorem suffixAvgPred_mem_Icc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ} (hk : 1 ≤ k)
    (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) (x : 𝒳) :
    suffixAvgPred d ℋ k S x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [suffixAvgPred_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_lo : -(k : ℝ) ≤ ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x := by
    calc
      -(k : ℝ) = ∑ _r : Fin k, (-1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ (symmLooScore_mem_Icc d ℋ _ x).1
  have hsum_hi : ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _r : Fin k, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ (symmLooScore_mem_Icc d ℋ _ x).2
      _ = (k : ℝ) := by simp
  constructor
  · rw [show (-1 : ℝ) = (k : ℝ)⁻¹ * (-(k : ℝ)) by field_simp [hk_pos.ne']]
    exact mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hk_pos.le)
  · rw [inv_mul_le_iff₀ hk_pos]
    linarith

/-- Under `HasCountableTrace ℋ` and hypothesis measurability, `suffixAvgPred d ℋ k` is jointly
measurable in `(S, x)`. -/
theorem measurable_uncurry_suffixAvgPred {𝒳 : Type*} [MeasurableSpace 𝒳] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    (k : ℕ) :
    Measurable (Function.uncurry (suffixAvgPred d ℋ k)) := by
  have heq : Function.uncurry (suffixAvgPred d ℋ k) = fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × 𝒳 ↦
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        Function.uncurry (symmLooScore d ℋ (t := k + r.1)) (suffixPrefix r p.1, p.2) := by
    ext ⟨S, x⟩
    rfl
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  have hproj : Measurable (fun p : (Fin (2 * k - 1) → 𝒳 × ℤˣ) × 𝒳 ↦
      (suffixPrefix r p.1, p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply (suffixPrefixIdx r i)).comp measurable_fst
  exact (measurable_uncurry_symmLooScore d hℋ_meas htr (k + r.1)).comp hproj

/-- **Suffix-averaged excess risk decomposition (`\eqref{eq:risk-target}`)**: for `1 ≤ k`, a
probability measure `P`, and any `h : 𝒳 → ℤˣ`,
$L(\widehat{p}) - L(h) = k^{-1} \sum_{r=0}^{k-1} (L(q_{k+r}) - L(h))$. -/
theorem scoreRisk_suffixAvgPred_sub {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} (hk : 1 ≤ k) (S : Fin (2 * k - 1) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    scoreRisk P (suffixAvgPred d ℋ k S) - binaryRisk P h =
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        (scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) - binaryRisk P h) := by
  have hkne : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcard : (((Finset.univ : Finset (Fin k)).card : ℝ))⁻¹ = (k : ℝ)⁻¹ := by simp
  have hm : ∀ r : Fin k, Measurable (symmLooScore d ℋ (suffixPrefix r S)) := fun r ↦ by
    have hcomp : symmLooScore d ℋ (suffixPrefix r S) =
        Function.uncurry (symmLooScore d ℋ (t := k + r.1)) ∘
          fun x : 𝒳 ↦ (suffixPrefix r S, x) := rfl
    rw [hcomp]
    exact (measurable_uncurry_symmLooScore d hℋ_meas htr (k + r.1)).comp
      (Measurable.prodMk measurable_const measurable_id)
  have havg := scoreRisk_finset_avg P (Finset.univ : Finset (Fin k)) Finset.univ_nonempty
    (fun r : Fin k ↦ symmLooScore d ℋ (suffixPrefix r S))
    (fun r _ ↦ hm r)
    (fun r _ x ↦ symmLooScore_mem_Icc d ℋ _ x)
  have hfn :
      (fun x ↦ (((Finset.univ : Finset (Fin k)).card : ℝ))⁻¹ *
        ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x) =
      suffixAvgPred d ℋ k S := by
    ext x
    exact congrArg (· * ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x) hcard
  have havg' : scoreRisk P (suffixAvgPred d ℋ k S) =
      (k : ℝ)⁻¹ * ∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) := by
    calc
      scoreRisk P (suffixAvgPred d ℋ k S)
          = scoreRisk P (fun x ↦ (((Finset.univ : Finset (Fin k)).card : ℝ))⁻¹ *
              ∑ r : Fin k, symmLooScore d ℋ (suffixPrefix r S) x) :=
            congrArg (scoreRisk P) hfn.symm
      _ = (((Finset.univ : Finset (Fin k)).card : ℝ))⁻¹ *
            ∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) := havg
      _ = (k : ℝ)⁻¹ * ∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) :=
            congrArg (· * _) hcard
  have hsum_const : ∑ _r : Fin k, binaryRisk P h = (k : ℝ) * binaryRisk P h := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_alg : ∀ a b : ℝ, (k : ℝ)⁻¹ * a - b = (k : ℝ)⁻¹ * (a - (k : ℝ) * b) := by
    intro a b
    field_simp [hk_pos.ne']
  calc
    scoreRisk P (suffixAvgPred d ℋ k S) - binaryRisk P h
        = (k : ℝ)⁻¹ * ∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) -
            binaryRisk P h := congrArg (fun x ↦ x - binaryRisk P h) havg'
    _ = (k : ℝ)⁻¹ * ((∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S))) -
          (k : ℝ) * binaryRisk P h) := h_alg _ _
    _ = (k : ℝ)⁻¹ * ((∑ r : Fin k, scoreRisk P (symmLooScore d ℋ (suffixPrefix r S))) -
          ∑ _r : Fin k, binaryRisk P h) := by
          rw [hsum_const]
    _ = (k : ℝ)⁻¹ * ∑ r : Fin k,
          (scoreRisk P (symmLooScore d ℋ (suffixPrefix r S)) - binaryRisk P h) := by
          rw [Finset.sum_sub_distrib]

end SuffixAveraging

/-! ### 3. Sequential Excess Loss Increments -/

section SeqExcessLoss

/-- Prefix index embedding from `Fin (k + r.1)` into `Fin (2 * k)` for `r : Fin k`. -/
def prefixIdx2k {k : ℕ} (r : Fin k) (i : Fin (k + r.1)) : Fin (2 * k) :=
  ⟨i.1, by have := r.isLt; omega⟩

/-- Held-out observation index `k + r.1` in `Fin (2 * k)` for `r : Fin k`. -/
def heldOutIdx2k {k : ℕ} (r : Fin k) : Fin (2 * k) :=
  ⟨k + r.1, by have := r.isLt; omega⟩

/-- Prefix of length `k + r.1` extracted from a sample `S : Fin (2 * k) → 𝒳 × ℤˣ`. -/
def samplePrefix2k {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k) → 𝒳 × ℤˣ) : Fin (k + r.1) → 𝒳 × ℤˣ :=
  fun i ↦ S (prefixIdx2k r i)

/-- Definitional expansion of `prefixIdx2k`. -/
lemma prefixIdx2k_def {k : ℕ} (r : Fin k) (i : Fin (k + r.1)) :
    prefixIdx2k r i = ⟨i.1, by have := r.isLt; omega⟩ := by rfl

/-- Coordinate value of `prefixIdx2k`. -/
@[simp]
theorem val_prefixIdx2k {k : ℕ} (r : Fin k) (i : Fin (k + r.1)) :
    (prefixIdx2k r i).1 = i.1 := by rw [prefixIdx2k_def]

/-- Definitional expansion of `heldOutIdx2k`. -/
lemma heldOutIdx2k_def {k : ℕ} (r : Fin k) :
    heldOutIdx2k r = ⟨k + r.1, by have := r.isLt; omega⟩ := by rfl

/-- Coordinate value of `heldOutIdx2k`. -/
@[simp]
theorem val_heldOutIdx2k {k : ℕ} (r : Fin k) :
    (heldOutIdx2k r).1 = k + r.1 := by rw [heldOutIdx2k_def]

/-- Definitional expansion of `samplePrefix2k`. -/
lemma samplePrefix2k_def {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k) → 𝒳 × ℤˣ) :
    samplePrefix2k r S = fun i ↦ S (prefixIdx2k r i) := by rfl

/-- Pointwise evaluation of `samplePrefix2k`. -/
@[simp]
theorem samplePrefix2k_apply {𝒳 : Type*} {k : ℕ} (r : Fin k)
    (S : Fin (2 * k) → 𝒳 × ℤˣ) (i : Fin (k + r.1)) :
    samplePrefix2k r S i = S (prefixIdx2k r i) := by rfl

/-- Sequential excess loss increment
$\Delta_{k+r+1, h} = \ell(q_{k+r}(X_{k+r+1}), Y_{k+r+1}) - \mathbf{1}\{h(X_{k+r+1}) \ne Y_{k+r+1}\}$
from Section 3.2 of `arXiv:2608.06363v1`. -/
def seqExcessLoss {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (r : Fin k) (S : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) : ℝ :=
  let z := S (heldOutIdx2k r)
  |symmLooScore d ℋ (samplePrefix2k r S) z.1 - ((z.2 : ℤ) : ℝ)| / 2 -
    (if h z.1 ≠ z.2 then (1 : ℝ) else 0)

/-- Definitional expansion of `seqExcessLoss`. -/
lemma seqExcessLoss_def {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (r : Fin k) (S : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    seqExcessLoss d ℋ r S h =
      |symmLooScore d ℋ (samplePrefix2k r S) (S (heldOutIdx2k r)).1 -
          (((S (heldOutIdx2k r)).2 : ℤ) : ℝ)| / 2 -
        (if h (S (heldOutIdx2k r)).1 ≠ (S (heldOutIdx2k r)).2 then (1 : ℝ) else 0) := by rfl

/-- `seqExcessLoss d ℋ r S h` always lies in `[-1, 1]`. -/
theorem seqExcessLoss_mem_Icc {𝒳 : Type*} (d : ℕ) (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (r : Fin k) (S : Fin (2 * k) → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    seqExcessLoss d ℋ r S h ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [seqExcessLoss_def]
  set z := S (heldOutIdx2k r)
  have hq := symmLooScore_mem_Icc d ℋ (samplePrefix2k r S) z.1
  have habs_nonneg : 0 ≤ |symmLooScore d ℋ (samplePrefix2k r S) z.1 - ((z.2 : ℤ) : ℝ)| / 2 :=
    by positivity
  have habs_le_one : |symmLooScore d ℋ (samplePrefix2k r S) z.1 - ((z.2 : ℤ) : ℝ)| / 2 ≤ 1 := by
    rw [div_le_one (by norm_num), abs_le]
    rcases Int.units_eq_one_or z.2 with hz | hz <;> simp only [hz] <;>
      constructor <;> norm_num <;> linarith [hq.1, hq.2]
  split_ifs <;> constructor <;> linarith

/-- Joint measurability of `fun S ↦ seqExcessLoss d ℋ r S h` in the sample `S`. -/
theorem measurable_seqExcessLoss {𝒳 : Type*} [MeasurableSpace 𝒳] (d : ℕ)
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {k : ℕ} (r : Fin k) {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    Measurable (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦ seqExcessLoss d ℋ r S h) := by
  have heq : (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦ seqExcessLoss d ℋ r S h) =
      fun S ↦ |Function.uncurry (symmLooScore d ℋ (t := k + r.1))
          (samplePrefix2k r S, (S (heldOutIdx2k r)).1) -
          (((S (heldOutIdx2k r)).2 : ℤ) : ℝ)| / 2 -
        (if h (S (heldOutIdx2k r)).1 ≠ (S (heldOutIdx2k r)).2 then (1 : ℝ) else 0) := by
    ext S; rfl
  rw [heq]
  have hpref : Measurable (samplePrefix2k (𝒳 := 𝒳) r) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (prefixIdx2k r i)
  have hz : Measurable (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦ S (heldOutIdx2k r)) :=
    measurable_pi_apply (heldOutIdx2k r)
  have hscore : Measurable (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦
      Function.uncurry (symmLooScore d ℋ (t := k + r.1))
        (samplePrefix2k r S, (S (heldOutIdx2k r)).1)) :=
    (measurable_uncurry_symmLooScore d hℋ_meas htr (k + r.1)).comp
      (hpref.prodMk (measurable_fst.comp hz))
  have hcast : Measurable (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) := by
    have heq_u : (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) = fun u : ℤˣ ↦ if u = 1 then (1 : ℝ) else -1 := by
      ext u
      rcases Int.units_eq_one_or u with h | h <;> simp [h]
    rw [heq_u]
    exact Measurable.ite ((measurable_units_int_iff id).mp measurable_id)
      measurable_const measurable_const
  have hlhs : Measurable (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦
      |Function.uncurry (symmLooScore d ℋ (t := k + r.1))
        (samplePrefix2k r S, (S (heldOutIdx2k r)).1) -
        (((S (heldOutIdx2k r)).2 : ℤ) : ℝ)| / 2) :=
    (continuous_abs.measurable.comp
      (hscore.sub (hcast.comp (measurable_snd.comp hz)))).div_const 2
  have hrhs : Measurable (fun S : Fin (2 * k) → 𝒳 × ℤˣ ↦
      if h (S (heldOutIdx2k r)).1 ≠ (S (heldOutIdx2k r)).2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_units_int_ne (hh.comp (measurable_fst.comp hz))
      (measurable_snd.comp hz)) measurable_const measurable_const
  exact hlhs.sub hrhs

end SeqExcessLoss

end

end Papers.arxiv_2608_06363
