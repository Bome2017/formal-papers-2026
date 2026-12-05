module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.RainwaterCompact
public import Papers.arxiv_2609_36306.ConvexlyAnalytic
public import Papers.arxiv_2609_36306.EpsSeparated

/-!
# Rainwater's Theorem for Convexly Analytic Sets of Signed Baire Measures

Formalizes the separation corollaries and main extension of Rainwater's theorem to convexly
analytic sets of signed Baire measures in David Preiss's note *"A note on Rainwater's Theorem"*
(`arXiv:2609.36306`), together with their $Z_\sigma$ refinements, under standard Lean axioms:

- `cor_T_0` and `cor_T_0_zSigma`: if $N \subseteq \mathcal{M}_s(X)$ is convexly analytic and
  $\mu \perp \nu$ for every $\nu \in N$, then $\mu$ sits on a Baire (respectively $Z_\sigma$) set
  $B \subseteq X$ with $|\nu|(B) \le 2\|\nu^-\|$ for all $\nu \in N$, proved by recursive Baire
  cylinder selection, compact-convex minimax separation, and usco shrinking.
- `cor_T_1` and `cor_T_1_zSigma`: quantitative variation bound
  $|\nu|(B) \le 2(\|\nu\| - \nu(h))$ for a single function $h \in C(X, [-1, 1])$, deduced by
  applying `cor_T_0` to $\{h\nu : \nu \in N\}$.
- `cor_T_2` and `cor_T_2_zSigma`: countable-family infimum bound
  $|\nu|(B) \le 2 \inf_{h \in H} (\|\nu\| - \nu(h))$ over countable $H \subseteq C(X, [-1, 1])$.
- `thm_T1` and `thm_T1_zSigma`: Rainwater's theorem for convexly analytic subsets
  $N \subseteq \mathcal{M}_s(X)$ satisfying condition $(\star)$ (`SatisfiesStar N`), producing a
  Baire (respectively $Z_\sigma$) carrier $B$ for $\mu$ whose complement supports every
  $\nu \in N$.

## Main declarations

- `cor_T_0`, `cor_T_0_zSigma`: Baire and $Z_\sigma$ separation with negative-part bound
  $|\nu|(B) \le 2\|\nu^-\|$.
- `cor_T_1`, `cor_T_1_zSigma`: Baire and $Z_\sigma$ separation with single-test-function bound
  $|\nu|(B) \le 2(\|\nu\| - \nu(h))$.
- `cor_T_2`, `cor_T_2_zSigma`: Baire and $Z_\sigma$ separation with countable-infimum bound over
  $H \subseteq C(X, [-1, 1])$.
- `thm_T1`, `thm_T1_zSigma`: Rainwater's theorem for convexly analytic sets of signed Baire
  measures satisfying `SatisfiesStar`.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:316-349`: `cor_T_0`.
- `Remark_on_Rainwaters_Theorem.tex:353-369`: `cor_T_1`.
- `Remark_on_Rainwaters_Theorem.tex:371-385`: `cor_T_2`.
- `Remark_on_Rainwaters_Theorem.tex:388-392`: `thm_T1`.
- `Remark_on_Rainwaters_Theorem.tex:475-478` (Remark on $Z_\sigma$ sets): `cor_T_0_zSigma`,
  `cor_T_1_zSigma`, `cor_T_2_zSigma`, `thm_T1_zSigma`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

section ConvexlyAnalyticSeparation

variable {X : Type*} [TopologicalSpace X]

/-! ### 1. Inner $Z_\sigma$ refinement of Baire support sets -/

/-- Any Baire set $B$ on which a signed Baire measure $\mu$ sits contains a $Z_\sigma$ subset
$Z \subseteq B$ on which $\mu$ still sits. -/
private lemma exists_zSigma_subset_sitsOn {μ : WeakSignedMeasure X} {B : Set X}
    (hsits : SitsOn (toSignedMeasureEquiv X μ) B) :
    ∃ Z : Set X, Z ⊆ B ∧ IsZSigma Z ∧ SitsOn (toSignedMeasureEquiv X μ) Z := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let ρ : Measure X := (toSignedMeasureEquiv X μ).totalVariation
  obtain ⟨hB_meas, hρ_Bc⟩ := sitsOn_iff_totalVariation_compl.mp hsits
  change ρ Bᶜ = 0 at hρ_Bc
  obtain ⟨Z, hZB, hZ_zSigma, hρ_diff⟩ := exists_zSigma_subset_null_diff ρ hB_meas
  refine ⟨Z, hZB, hZ_zSigma,
    sitsOn_iff_totalVariation_compl.mpr ⟨hZ_zSigma.measurableSet_baire, ?_⟩⟩
  change ρ Zᶜ = 0
  have hcov : Zᶜ ⊆ Bᶜ ∪ (B \ Z) := fun x hxZ ↦
    by_cases (fun hxB : x ∈ B ↦ Or.inr ⟨hxB, hxZ⟩) Or.inl
  have hle : ρ Zᶜ ≤ ρ Bᶜ + ρ (B \ Z) :=
    (measure_mono hcov).trans (measure_union_le _ _)
  rw [hρ_Bc, hρ_diff, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-! ### 2. Separation with negative-part variation bound (`cor_T_0`) -/

private lemma baireCylPrefix_update_mono (σ : ℕ → ℕ) (k : ℕ) :
    Monotone (fun m : ℕ ↦ baireCylPrefix (Function.update σ k m) (k + 1)) := by
  intro m₁ m₂ hm τ hτ
  rw [mem_baireCylPrefix_iff] at hτ ⊢
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
  · simpa [Function.update_of_ne hik.ne] using hτ i hi
  · have hτi : τ i ≤ m₁ := by simpa using hτ i hi
    simpa using hτi.trans hm

private lemma exists_update_not_isEpsSeparated {μ : WeakSignedMeasure X}
    {φ : (ℕ → ℕ) → Set (WeakSignedMeasure X)} {ε : ℝ} (hε : 0 ≤ ε)
    {σ : ℕ → ℕ} {k : ℕ}
    (hnot : ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix σ k)) ε) :
    ∃ m : ℕ,
      ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix (Function.update σ k m) (k + 1))) ε := by
  by_contra hall
  push Not at hall
  have hmono : Monotone
      (fun m : ℕ ↦ uscoImage φ (baireCylPrefix (Function.update σ k m) (k + 1))) :=
    fun m₁ m₂ hm ↦ uscoImage_mono φ (baireCylPrefix_update_mono σ k hm)
  have hbdd : BddAbove (Set.range (fun _ : ℕ ↦ ε)) := ⟨ε, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hsep := lemma_s1 hmono (fun _ ↦ hε) hbdd hall
  have hunion :
      (⋃ m : ℕ, uscoImage φ (baireCylPrefix (Function.update σ k m) (k + 1))) =
        uscoImage φ (baireCylPrefix σ k) := by
    rw [← uscoImage_iUnion, iUnion_baireCylPrefix_update_succ]
  have hlim : Filter.limsup (fun _ : ℕ ↦ ε) atTop = ε := tendsto_const_nhds.limsup_eq
  rw [hunion, hlim] at hsep
  exact hnot hsep

private lemma exists_seq_forall_not_isEpsSeparated {μ : WeakSignedMeasure X}
    {φ : (ℕ → ℕ) → Set (WeakSignedMeasure X)} {N : Set (WeakSignedMeasure X)}
    (hφ_univ : uscoImage φ Set.univ = N) {ε : ℝ} (hε : 0 ≤ ε)
    (hnot : ¬ IsEpsSeparated μ N ε) :
    ∃ σ : ℕ → ℕ, ∀ k : ℕ, ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix σ k)) ε := by
  classical
  let step : (k : ℕ) →
      {f : ℕ → ℕ // ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix f k)) ε} →
      {f : ℕ → ℕ // ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix f (k + 1))) ε} :=
    fun k p ↦
      let hex := exists_update_not_isEpsSeparated hε p.2
      ⟨Function.update p.1 k (Classical.choose hex), Classical.choose_spec hex⟩
  let seq : (k : ℕ) →
      {f : ℕ → ℕ // ¬ IsEpsSeparated μ (uscoImage φ (baireCylPrefix f k)) ε} :=
    Nat.rec ⟨fun _ ↦ 0, by simpa [baireCylPrefix_zero, hφ_univ] using hnot⟩ step
  let σ : ℕ → ℕ := fun i ↦ (seq (i + 1)).1 i
  have hagree : ∀ k : ℕ, ∀ i < k, σ i = (seq k).1 i := by
    intro k
    induction k with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · have hstep : (seq (k + 1)).1 i = (seq k).1 i := by
          change Function.update (seq k).1 k _ i = (seq k).1 i
          exact Function.update_of_ne hik.ne _ (seq k).1
        rw [hstep]
        exact ih i hik
      · rfl
  refine ⟨σ, fun k ↦ ?_⟩
  rw [baireCylPrefix_congr (hagree k)]
  exact (seq k).2

private lemma totalVariation_toSignedMeasure_eq (ρ : @Measure X (TauCeti.baire X))
    [hρ : @IsFiniteMeasure X (TauCeti.baire X) ρ] :
    @SignedMeasure.totalVariation X (TauCeti.baire X)
        (@Measure.toSignedMeasure X (TauCeti.baire X) ρ hρ) = ρ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hjd := SignedMeasure.toJordanDecomposition_eq
    (s := @Measure.toSignedMeasure X (TauCeti.baire X) ρ hρ)
    (j := (⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition X))
    (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.totalVariation, hjd]

private lemma isEpsSeparated_of_isConvexlyAnalytic {N : Set (WeakSignedMeasure X)}
    (hN : IsConvexlyAnalytic N) {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {ε : ℝ} (hε : 0 < ε) :
    IsEpsSeparated μ N ε := by
  let _ : MeasurableSpace X := TauCeti.baire X
  by_contra hnot
  obtain ⟨φ, hφ_usco, hφ_univ, hφ_conv⟩ := isConvexlyAnalytic_iff.mp hN
  obtain ⟨σ, hσ_not⟩ := exists_seq_forall_not_isEpsSeparated hφ_univ hε.le hnot
  let K_σ : Set (WeakSignedMeasure X) := uscoImage φ (baireCylBox σ)
  let C_σ : Set (WeakSignedMeasure X) := closure (convexHull ℝ K_σ)
  have hK_comp : IsCompact K_σ := hφ_usco.isCompact_uscoImage (isCompact_baireCylBox σ)
  have hC_sub : C_σ ⊆ N := hφ_conv (baireCylBox σ) (isCompact_baireCylBox σ)
  have hC_comp : IsCompact C_σ := isCompact_closure_convexHull_weakSignedMeasure hK_comp
  have hC_conv : Convex ℝ C_σ := (convex_convexHull ℝ K_σ).closure
  let ρ : Measure X := (toSignedMeasureEquiv X μ).totalVariation
  let μ_abs : WeakSignedMeasure X := ofFiniteBaireMeasure ρ
  have hperp_abs : ∀ m ∈ ({μ_abs} : Set (WeakSignedMeasure X)), ∀ ν ∈ C_σ,
      toSignedMeasureEquiv X m ⟂ᵥ toSignedMeasureEquiv X ν := by
    rintro m rfl ν hν
    rw [SignedMeasure.mutuallySingular_iff]
    change (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).totalVariation ⟂ₘ _
    rw [totalVariation_toSignedMeasure_eq ρ, ← SignedMeasure.mutuallySingular_iff]
    exact hperp ν (hC_sub hν)
  obtain ⟨f, hf_mem, hf_M, hf_C⟩ :=
    lemma_rn isCompact_singleton (convex_singleton μ_abs) hC_comp hC_conv hperp_abs hε
  have hμ_int_le : (∫ x, (1 - f x) ∂ρ) ≤ ε := by
    have heval_lt : evalBCF μ_abs (1 - f) < ε :=
      (le_abs_self _).trans_lt (hf_M μ_abs rfl)
    rw [evalBCF_ofFiniteBaireMeasure] at heval_lt
    exact heval_lt.le
  let G : Set (WeakSignedMeasure X) := {ν : WeakSignedMeasure X | evalBCF ν f < ε}
  have hG_open : IsOpen G := isOpen_lt (continuous_evalBCF f) continuous_const
  have hbox_sub : baireCylBox σ ⊆ {τ : ℕ → ℕ | φ τ ⊆ G} := by
    intro τ hτ ν hν
    have hν_C : ν ∈ C_σ := subset_closure (subset_convexHull ℝ K_σ (subset_uscoImage_of_mem hτ hν))
    exact (le_abs_self _).trans_lt (hf_C ν hν_C)
  obtain ⟨k, hk⟩ := exists_baireCylPrefix_subset ((isUsco_iff.mp hφ_usco).2 G hG_open) hbox_sub
  have hsep_k : IsEpsSeparated μ (uscoImage φ (baireCylPrefix σ k)) ε := by
    refine IsEpsSeparated.of_continuous hε.le hf_mem hμ_int_le ?_
    intro ν hν
    obtain ⟨τ, hτ, hν_φ⟩ := mem_uscoImage_iff.mp hν
    exact le_of_lt (hk hτ hν_φ)
  exact hσ_not k hsep_k

/-- If $N \subseteq \mathcal{M}_s(X)$ is convexly analytic and $\mu \in \mathcal{M}_s(X)$ is
mutually singular with every $\nu \in N$, then $\mu$ sits on a Baire set $B \subseteq X$ such that
$|\nu|(B) \le 2\|\nu^-\|$ for every $\nu \in N$. -/
theorem cor_T_0 {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ B : Set X, MeasurableSet[TauCeti.baire X] B ∧
      SitsOn (toSignedMeasureEquiv X μ) B ∧
      ∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real B ≤
          2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
            (@JordanDecomposition.negPart X (TauCeti.baire X)
              (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
                (toSignedMeasureEquiv X ν))).toSignedMeasure) := by
  let ε_seq : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
  have hε_nn : ∀ i, 0 ≤ ε_seq i := fun i ↦ by positivity
  have hε_bdd : BddAbove (Set.range ε_seq) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
  have hsep_i : ∀ i : ℕ, IsEpsSeparated μ N (ε_seq i) := fun i ↦
    isEpsSeparated_of_isConvexlyAnalytic hN hperp (by positivity)
  have hsep_lim := lemma_s1 (N := fun _ : ℕ ↦ N) monotone_const hε_nn hε_bdd hsep_i
  have hlim : Filter.limsup ε_seq atTop = 0 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.limsup_eq
  rw [iUnion_const, hlim] at hsep_lim
  exact sitsOn_of_isEpsSeparated_zero hsep_lim

/-- $Z_\sigma$ refinement of `cor_T_0`: if $N \subseteq \mathcal{M}_s(X)$ is convexly analytic and
$\mu \in \mathcal{M}_s(X)$ is mutually singular with every $\nu \in N$, then $\mu$ sits on a
$Z_\sigma$ set $Z \subseteq X$ such that $|\nu|(Z) \le 2\|\nu^-\|$ for every $\nu \in N$. -/
theorem cor_T_0_zSigma {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ Z : Set X, IsZSigma Z ∧
      SitsOn (toSignedMeasureEquiv X μ) Z ∧
      ∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real Z ≤
          2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
            (@JordanDecomposition.negPart X (TauCeti.baire X)
              (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
                (toSignedMeasureEquiv X ν))).toSignedMeasure) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨B, -, hμ_B, hν_B⟩ := cor_T_0 hN hperp
  obtain ⟨Z, hZB, hZ_zSigma, hμ_Z⟩ := exists_zSigma_subset_sitsOn hμ_B
  refine ⟨Z, hZ_zSigma, hμ_Z, fun ν hν ↦ ?_⟩
  exact (measureReal_mono hZB).trans (hν_B ν hν)

/-! ### 3. Quantitative variation bound for a single test function (`cor_T_1`) -/

private lemma radonNorm_negPart_eq_real_univ (σ : @SignedMeasure X (TauCeti.baire X)) :
    @SignedMeasure.radonNorm X (TauCeti.baire X)
        (@JordanDecomposition.negPart X (TauCeti.baire X)
          (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) σ)).toSignedMeasure =
      (@JordanDecomposition.negPart X (TauCeti.baire X)
        (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) σ)).real Set.univ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [SignedMeasure.radonNorm_def, totalVariation_toSignedMeasure_eq]

private lemma signedMeasure_apply_le_totalVariation_real
    (σ : @SignedMeasure X (TauCeti.baire X)) {E : Set X}
    (hE : MeasurableSet[TauCeti.baire X] E) :
    σ E ≤ (@SignedMeasure.totalVariation X (TauCeti.baire X) σ).real E := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [σ.apply_eq_posPart_real_sub_negPart_real hE, SignedMeasure.totalVariation,
    measureReal_add_apply]
  have hn : 0 ≤ σ.toJordanDecomposition.negPart.real E := measureReal_nonneg
  linarith

/-- If $N \subseteq \mathcal{M}_s(X)$ is convexly analytic, $\mu \in \mathcal{M}_s(X)$ satisfies
$\mu \perp \nu$ for every $\nu \in N$, and $h \in C_b(X, \mathbb{R})$ takes values in $[-1, 1]$,
then $\mu$ sits on a Baire set $B \subseteq X$ such that $|\nu|(B) \le 2(\|\nu\| - \nu(h))$ for
every $\nu \in N$. -/
theorem cor_T_1 {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {h : X →ᵇ ℝ} (hh : ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ B : Set X, MeasurableSet[TauCeti.baire X] B ∧
      SitsOn (toSignedMeasureEquiv X μ) B ∧
      ∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real B ≤
          2 * ((@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
            evalBCF ν h) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hh_abs : ∀ x, |h x| ≤ 1 := fun x ↦ abs_le.mpr (hh x)
  have hN_img : IsConvexlyAnalytic (withDensityBaire h '' N) :=
    hN.image_withDensityBaire h
  have hperp_img : ∀ ξ ∈ withDensityBaire h '' N,
      toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ξ := by
    rintro _ ⟨ν, hν, rfl⟩
    exact mutuallySingular_withDensityBaire_right h (hperp ν hν)
  obtain ⟨B, hB_meas, hμ_B, h_img_B⟩ := cor_T_0 hN_img hperp_img
  refine ⟨B, hB_meas, hμ_B, fun ν hν ↦ ?_⟩
  let σ := toSignedMeasureEquiv X ν
  let σ_h := toSignedMeasureEquiv X (withDensityBaire h ν)
  have hhν_B : σ_h.totalVariation.real B ≤ σ.radonNorm - evalBCF ν h := by
    have h0 := h_img_B (withDensityBaire h ν) ⟨ν, hν, rfl⟩
    rw [radonNorm_negPart_eq_real_univ] at h0
    exact h0.trans (two_mul_negPart_withDensityBaire_le hh_abs ν)
  have hsplit_tv : σ.totalVariation.real B = σ.radonNorm - σ.totalVariation.real Bᶜ := by
    have hunion : σ.totalVariation.real (B ∪ Bᶜ) =
        σ.totalVariation.real B + σ.totalVariation.real Bᶜ :=
      measureReal_union disjoint_compl_right hB_meas.compl
    rw [union_compl_self, ← SignedMeasure.radonNorm_def] at hunion
    linarith
  have hσh_compl_le : σ_h Bᶜ ≤ σ.totalVariation.real Bᶜ := by
    have h1 : σ_h Bᶜ ≤ σ_h.totalVariation.real Bᶜ :=
      signedMeasure_apply_le_totalVariation_real σ_h hB_meas.compl
    have h2 : σ_h.totalVariation Bᶜ ≤ σ.totalVariation Bᶜ := by
      rw [totalVariation_withDensityBaire, withDensity_apply _ hB_meas.compl]
      calc ∫⁻ x in Bᶜ, ‖h x‖ₑ ∂σ.totalVariation
          ≤ ∫⁻ _ in Bᶜ, (1 : ℝ≥0∞) ∂σ.totalVariation := by
            refine lintegral_mono fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_one.mpr (hh_abs x)
        _ = σ.totalVariation Bᶜ := by simp
    have h2_real : σ_h.totalVariation.real Bᶜ ≤ σ.totalVariation.real Bᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) h2
    exact h1.trans h2_real
  have hσh_univ : σ_h Set.univ = evalBCF ν h := by
    rw [← baireSignedIntegral_const_one]
    change evalBCF (withDensityBaire h ν) 1 = evalBCF ν h
    rw [evalBCF_withDensityBaire, mul_one]
  have hσh_add : σ_h B + σ_h Bᶜ = evalBCF ν h := by
    have hu := VectorMeasure.of_union (v := σ_h) disjoint_compl_right hB_meas hB_meas.compl
    rw [union_compl_self, hσh_univ] at hu
    exact hu.symm
  have hσh_B_le : σ_h B ≤ σ_h.totalVariation.real B :=
    signedMeasure_apply_le_totalVariation_real σ_h hB_meas
  linarith

/-- $Z_\sigma$ refinement of `cor_T_1`: if $N \subseteq \mathcal{M}_s(X)$ is convexly analytic,
$\mu \in \mathcal{M}_s(X)$ satisfies $\mu \perp \nu$ for every $\nu \in N$, and
$h \in C_b(X, \mathbb{R})$ takes values in $[-1, 1]$, then $\mu$ sits on a $Z_\sigma$ set
$Z \subseteq X$ such that $|\nu|(Z) \le 2(\|\nu\| - \nu(h))$ for every $\nu \in N$. -/
theorem cor_T_1_zSigma {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {h : X →ᵇ ℝ} (hh : ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ Z : Set X, IsZSigma Z ∧
      SitsOn (toSignedMeasureEquiv X μ) Z ∧
      ∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real Z ≤
          2 * ((@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
            evalBCF ν h) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨B, -, hμ_B, hν_B⟩ := cor_T_1 hN hperp hh
  obtain ⟨Z, hZB, hZ_zSigma, hμ_Z⟩ := exists_zSigma_subset_sitsOn hμ_B
  refine ⟨Z, hZ_zSigma, hμ_Z, fun ν hν ↦ ?_⟩
  exact (measureReal_mono hZB).trans (hν_B ν hν)

/-! ### 4. Countable-infimum variation bound (`cor_T_2`) and Rainwater's theorem (`thm_T1`) -/

/-- If $N \subseteq \mathcal{M}_s(X)$ is convexly analytic, $\mu \in \mathcal{M}_s(X)$ satisfies
$\mu \perp \nu$ for every $\nu \in N$, and $H \subseteq C_b(X, \mathbb{R})$ is a countable family
of functions taking values in $[-1, 1]$, then $\mu$ sits on a Baire set $B \subseteq X$ such that
$|\nu|(B) \le 2(\|\nu\| - \nu(h))$ for all $\nu \in N$ and $h \in H$, and hence
$|\nu|(B) \le 2 \inf_{h \in H} (\|\nu\| - \nu(h))$ whenever $H$ is nonempty. -/
theorem cor_T_2 {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {H : Set (X →ᵇ ℝ)} (hH_cnt : H.Countable)
    (hH_bdd : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ B : Set X, MeasurableSet[TauCeti.baire X] B ∧
      SitsOn (toSignedMeasureEquiv X μ) B ∧
      ∀ ν ∈ N,
        (∀ h ∈ H,
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real B ≤
            2 * ((@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
              evalBCF ν h)) ∧
        (H.Nonempty →
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real B ≤
            2 * sInf {y : ℝ | ∃ h ∈ H,
              (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
                evalBCF ν h = y}) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have : Countable H := hH_cnt.to_subtype
  choose B_of hB_meas hB_sits hB_le using fun p : H ↦
    cor_T_1 hN hperp (hH_bdd p.1 p.2)
  let B : Set X := ⋂ p : H, B_of p
  have hB_m : MeasurableSet B := MeasurableSet.iInter hB_meas
  have hμ_B : SitsOn (toSignedMeasureEquiv X μ) B := by
    rw [sitsOn_iff_totalVariation_compl]
    refine ⟨hB_m, ?_⟩
    change (toSignedMeasureEquiv X μ).totalVariation Bᶜ = 0
    rw [show Bᶜ = ⋃ p : H, (B_of p)ᶜ from compl_iInter B_of, measure_iUnion_null_iff]
    intro p
    exact (sitsOn_iff_totalVariation_compl.mp (hB_sits p)).2
  refine ⟨B, hB_m, hμ_B, fun ν hν ↦ ?_⟩
  have h_all : ∀ h ∈ H,
      (toSignedMeasureEquiv X ν).totalVariation.real B ≤
        2 * ((toSignedMeasureEquiv X ν).radonNorm - evalBCF ν h) := fun h hh ↦
    (measureReal_mono (iInter_subset B_of ⟨h, hh⟩)).trans (hB_le ⟨h, hh⟩ ν hν)
  refine ⟨h_all, fun ⟨h₀, hh₀⟩ ↦ ?_⟩
  let S_ν : Set ℝ :=
    {y : ℝ | ∃ h ∈ H, (toSignedMeasureEquiv X ν).radonNorm - evalBCF ν h = y}
  have hS_ne : S_ν.Nonempty := ⟨(toSignedMeasureEquiv X ν).radonNorm - evalBCF ν h₀, h₀, hh₀, rfl⟩
  have hhalf_le : ∀ y ∈ S_ν, (toSignedMeasureEquiv X ν).totalVariation.real B / 2 ≤ y := by
    rintro _ ⟨h, hh, rfl⟩
    linarith [h_all h hh]
  have hcsInf :
      (toSignedMeasureEquiv X ν).totalVariation.real B / 2 ≤ sInf S_ν :=
    le_csInf hS_ne hhalf_le
  linarith

/-- $Z_\sigma$ refinement of `cor_T_2`: if $N \subseteq \mathcal{M}_s(X)$ is convexly analytic,
$\mu \in \mathcal{M}_s(X)$ satisfies $\mu \perp \nu$ for every $\nu \in N$, and
$H \subseteq C_b(X, \mathbb{R})$ is a countable family of functions taking values in $[-1, 1]$,
then $\mu$ sits on a $Z_\sigma$ set $Z \subseteq X$ satisfying $|\nu|(Z) \le 2(\|\nu\| - \nu(h))$
for all $\nu \in N$ and $h \in H$, and $|\nu|(Z) \le 2 \inf_{h \in H} (\|\nu\| - \nu(h))$ whenever
$H$ is nonempty. -/
theorem cor_T_2_zSigma {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν)
    {H : Set (X →ᵇ ℝ)} (hH_cnt : H.Countable)
    (hH_bdd : ∀ h ∈ H, ∀ x, h x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ Z : Set X, IsZSigma Z ∧
      SitsOn (toSignedMeasureEquiv X μ) Z ∧
      ∀ ν ∈ N,
        (∀ h ∈ H,
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real Z ≤
            2 * ((@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
              evalBCF ν h)) ∧
        (H.Nonempty →
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real Z ≤
            2 * sInf {y : ℝ | ∃ h ∈ H,
              (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
                evalBCF ν h = y}) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨B, -, hμ_B, hν_B⟩ := cor_T_2 hN hperp hH_cnt hH_bdd
  obtain ⟨Z, hZB, hZ_zSigma, hμ_Z⟩ := exists_zSigma_subset_sitsOn hμ_B
  refine ⟨Z, hZ_zSigma, hμ_Z, fun ν hν ↦ ?_⟩
  have hmono :
      (toSignedMeasureEquiv X ν).totalVariation.real Z ≤
        (toSignedMeasureEquiv X ν).totalVariation.real B :=
    measureReal_mono hZB
  exact ⟨fun h hh ↦ hmono.trans ((hν_B ν hν).1 h hh),
    fun hne ↦ hmono.trans ((hν_B ν hν).2 hne)⟩

private lemma nonempty_and_csInf_sub_eq_zero_of_isLUB {H : Set (X →ᵇ ℝ)}
    {ν : WeakSignedMeasure X}
    (hlub : IsLUB {y : ℝ | ∃ h ∈ H, evalBCF ν h = y}
      (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν))) :
    H.Nonempty ∧
      sInf {y : ℝ | ∃ h ∈ H,
        (@SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) -
          evalBCF ν h = y} = 0 := by
  let r := @SignedMeasure.radonNorm X (TauCeti.baire X) (toSignedMeasureEquiv X ν)
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, -⟩ := (lt_isLUB_iff hlub).mp (sub_lt_self r zero_lt_one)
  refine ⟨⟨h₀, hh₀⟩, IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨r - evalBCF ν h₀, h₀, hh₀, rfl⟩⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact sub_nonneg.mpr (hlub.1 ⟨h, hh, rfl⟩)
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨h, hh, rfl⟩, hgt⟩ := (lt_isLUB_iff hlub).mp (sub_lt_self r hε)
    have hle : b ≤ r - evalBCF ν h := hb ⟨h, hh, rfl⟩
    linarith

/-- Extension of Rainwater's theorem to convexly analytic sets of signed Baire measures: if
$N \subseteq \mathcal{M}_s(X)$ is convexly analytic, satisfies `SatisfiesStar N`, and
$\mu \in \mathcal{M}_s(X)$ satisfies $\mu \perp \nu$ for every $\nu \in N$, then $\mu$ sits on a
Baire set $B \subseteq X$ such that every $\nu \in N$ sits on $X \setminus B$. -/
theorem thm_T1 {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    (hN_star : SatisfiesStar N) {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ B : Set X, MeasurableSet[TauCeti.baire X] B ∧
      SitsOn (toSignedMeasureEquiv X μ) B ∧
      ∀ ν ∈ N, SitsOn (toSignedMeasureEquiv X ν) Bᶜ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨H, hH_cnt, hH_bdd, hH_lub⟩ := satisfiesStar_iff.mp hN_star
  obtain ⟨B, hB_meas, hμ_B, hν_B⟩ := cor_T_2 hN hperp hH_cnt hH_bdd
  refine ⟨B, hB_meas, hμ_B, fun ν hν ↦ ?_⟩
  rw [sitsOn_iff_totalVariation_compl, compl_compl]
  refine ⟨hB_meas.compl, ?_⟩
  let τ : Measure X := (toSignedMeasureEquiv X ν).totalVariation
  change τ B = 0
  obtain ⟨hH_ne, hcsInf⟩ := nonempty_and_csInf_sub_eq_zero_of_isLUB (hH_lub ν hν)
  have hle_zero : τ.real B ≤ 0 := by
    have hbound := (hν_B ν hν).2 hH_ne
    rwa [hcsInf, mul_zero] at hbound
  have hreal0 : τ.real B = 0 := le_antisymm hle_zero measureReal_nonneg
  rw [← ENNReal.ofReal_toReal (measure_ne_top τ B), ← measureReal_def, hreal0, ENNReal.ofReal_zero]

/-- $Z_\sigma$ refinement of `thm_T1`: if $N \subseteq \mathcal{M}_s(X)$ is convexly analytic,
satisfies `SatisfiesStar N`, and $\mu \in \mathcal{M}_s(X)$ satisfies $\mu \perp \nu$ for every
$\nu \in N$, then $\mu$ sits on a $Z_\sigma$ set $Z \subseteq X$ such that every $\nu \in N$ sits
on $X \setminus Z$. -/
theorem thm_T1_zSigma {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N)
    (hN_star : SatisfiesStar N) {μ : WeakSignedMeasure X}
    (hperp : ∀ ν ∈ N, toSignedMeasureEquiv X μ ⟂ᵥ toSignedMeasureEquiv X ν) :
    ∃ Z : Set X, IsZSigma Z ∧
      SitsOn (toSignedMeasureEquiv X μ) Z ∧
      ∀ ν ∈ N, SitsOn (toSignedMeasureEquiv X ν) Zᶜ := by
  obtain ⟨B, -, hμ_B, hν_B⟩ := thm_T1 hN hN_star hperp
  obtain ⟨Z, hZB, hZ_zSigma, hμ_Z⟩ := exists_zSigma_subset_sitsOn hμ_B
  refine ⟨Z, hZ_zSigma, hμ_Z, fun ν hν ↦ ?_⟩
  exact (hν_B ν hν).mono hZ_zSigma.measurableSet_baire.compl (compl_subset_compl.mpr hZB)

end ConvexlyAnalyticSeparation

end Papers.arxiv_2609_36306
