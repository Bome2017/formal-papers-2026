module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.WithDensityBaire

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# $\varepsilon$-Separation of Signed Baire Measures and Increasing-Union Stability

Formalizes $\varepsilon$-separation of a signed Baire measure $\mu \in \mathcal{M}_s(X)$ from a
subset $N \subseteq \mathcal{M}_s(X)$ and its stability under countable increasing unions in
David Preiss's note *"A note on Rainwater's Theorem"* (`arXiv:2609.36306`):

- `IsEpsSeparated`: $\mu$ is $\varepsilon$-separated from $N$ ($\varepsilon \ge 0$) if some Baire
  measurable $f : X \to [0, 1]$ satisfies $\int (1 - f)\, d|\mu| \le \varepsilon$ and
  $\int f\, d|\nu| \le \varepsilon + 2\|\nu^-\|$ for all $\nu \in N$.
- Monotonicity in $N$ (`IsEpsSeparated.mono_set`) and $\varepsilon$ (`IsEpsSeparated.mono_eps`),
  sufficient condition via bounded continuous functions (`IsEpsSeparated.of_continuous`), and the
  zero-separation support extraction (`sitsOn_of_isEpsSeparated_zero`).
- `lemma_s1`: if $N_0 \subseteq N_1 \subseteq \cdots$ and $\mu$ is $\varepsilon_i$-separated from
  $N_i$ with $\varepsilon_i \ge 0$ bounded above, then $\mu$ is
  $(\limsup_{i \to \infty} \varepsilon_i)$-separated from $\bigcup_i N_i$, proved via weak
  sequential compactness in $L^2(|\mu|)$, Mazur's lemma, almost-everywhere subsequence extraction,
  and dominated convergence.

## Main declarations

- `IsEpsSeparated`, `isEpsSeparated_def`, `isEpsSeparated_iff`: $\varepsilon$-separation of a
  signed Baire measure from a set of signed Baire measures.
- `IsEpsSeparated.mono_set`, `IsEpsSeparated.mono_eps`: monotonicity in the target set and
  tolerance.
- `IsEpsSeparated.of_continuous`: criterion for $\varepsilon$-separation witnessed by
  $f \in C_b(X, [0, 1])$.
- `sitsOn_of_isEpsSeparated_zero`: extraction of a Baire support set $B = \{x \mid f(x) = 1\}$
  from $0$-separation.
- `lemma_s1`: stability of $\varepsilon$-separation along countable increasing unions.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:280-284`: `IsEpsSeparated`.
- `Remark_on_Rainwaters_Theorem.tex:286-314`: `lemma_s1`.
- `Remark_on_Rainwaters_Theorem.tex:326-330`, `346-348` (opening and closing steps of Corollary
  `\label{T-0}`): `sitsOn_of_isEpsSeparated_zero`, `IsEpsSeparated.of_continuous`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

section EpsSeparated

variable {X : Type*} [TopologicalSpace X]

/-! ### 1. Definition of $\varepsilon$-separation and basic properties -/

/-- A signed Baire measure $\mu \in \mathcal{M}_s(X)$ is $\varepsilon$-separated from a subset
$N \subseteq \mathcal{M}_s(X)$, where $\varepsilon \ge 0$, if there exists a Baire measurable
function $f : X \to [0, 1]$ such that $\int (1 - f)\, d|\mu| \le \varepsilon$ and
$\int f\, d|\nu| \le \varepsilon + 2\|\nu^-\|$ for every $\nu \in N$. -/
def IsEpsSeparated (μ : WeakSignedMeasure X) (N : Set (WeakSignedMeasure X))
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ f : X → ℝ, Measurable[TauCeti.baire X] f ∧
    (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
        (fun x ↦ 1 - f x) ≤ ε ∧
    ∀ ν ∈ N,
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
          (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) f ≤
        ε + 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
          (@JordanDecomposition.negPart X (TauCeti.baire X)
            (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
              (toSignedMeasureEquiv X ν))).toSignedMeasure)

/-- Unapplied definitional characterization of `IsEpsSeparated`. -/
theorem isEpsSeparated_def (μ : WeakSignedMeasure X) (N : Set (WeakSignedMeasure X))
    (ε : ℝ) :
    IsEpsSeparated μ N ε ↔
      0 ≤ ε ∧ ∃ f : X → ℝ, Measurable[TauCeti.baire X] f ∧
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
            (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
            (fun x ↦ 1 - f x) ≤ ε ∧
        ∀ ν ∈ N,
          @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
              (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) f ≤
            ε + 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
              (@JordanDecomposition.negPart X (TauCeti.baire X)
                (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
                  (toSignedMeasureEquiv X ν))).toSignedMeasure) :=
  Iff.rfl

/-- Characterization of `IsEpsSeparated`. -/
@[simp, grind =]
theorem isEpsSeparated_iff {μ : WeakSignedMeasure X} {N : Set (WeakSignedMeasure X)}
    {ε : ℝ} :
    IsEpsSeparated μ N ε ↔
      0 ≤ ε ∧ ∃ f : X → ℝ, Measurable[TauCeti.baire X] f ∧
        (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
            (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
            (fun x ↦ 1 - f x) ≤ ε ∧
        ∀ ν ∈ N,
          @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
              (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)) f ≤
            ε + 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
              (@JordanDecomposition.negPart X (TauCeti.baire X)
                (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
                  (toSignedMeasureEquiv X ν))).toSignedMeasure) :=
  Iff.rfl

private lemma radonNorm_toSignedMeasure_eq_real_univ (ρ : @Measure X (TauCeti.baire X))
    [hρ : @IsFiniteMeasure X (TauCeti.baire X) ρ] :
    @SignedMeasure.radonNorm X (TauCeti.baire X)
        (@Measure.toSignedMeasure X (TauCeti.baire X) ρ hρ) =
      ρ.real Set.univ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hjd := SignedMeasure.toJordanDecomposition_eq
    (s := @Measure.toSignedMeasure X (TauCeti.baire X) ρ hρ)
    (j := (⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ : JordanDecomposition X))
    (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.radonNorm_def, SignedMeasure.totalVariation, hjd]

private lemma integrable_of_measurable_Icc (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] {f : X → ℝ}
    (hf_meas : Measurable[TauCeti.baire X] f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    @Integrable ℝ _ _ X (TauCeti.baire X) f ρ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]
  exact (hf_mem x).2

/-- Monotonicity of `IsEpsSeparated` with respect to shrinking the target set of measures. -/
theorem IsEpsSeparated.mono_set {μ : WeakSignedMeasure X}
    {N₁ N₂ : Set (WeakSignedMeasure X)} {ε : ℝ}
    (h : IsEpsSeparated μ N₂ ε) (hsub : N₁ ⊆ N₂) :
    IsEpsSeparated μ N₁ ε := by
  rcases h with ⟨hε, f, hf_meas, hf_mem, hμ, hν⟩
  exact ⟨hε, f, hf_meas, hf_mem, hμ, fun ν hν₁ ↦ hν ν (hsub hν₁)⟩

/-- Monotonicity of `IsEpsSeparated` with respect to increasing the tolerance $\varepsilon$. -/
theorem IsEpsSeparated.mono_eps {μ : WeakSignedMeasure X}
    {N : Set (WeakSignedMeasure X)} {ε₁ ε₂ : ℝ}
    (h : IsEpsSeparated μ N ε₁) (hle : ε₁ ≤ ε₂) :
    IsEpsSeparated μ N ε₂ := by
  rcases h with ⟨hε₁, f, hf_meas, hf_mem, hμ, hν⟩
  refine ⟨hε₁.trans hle, f, hf_meas, hf_mem, hμ.trans hle, fun ν hνN ↦ ?_⟩
  exact (hν ν hνN).trans (by linarith)

/-- If $f \in C_b(X, \mathbb{R})$ takes values in $[0, 1]$, satisfies
$\int (1 - f)\, d|\mu| \le \varepsilon$ ($\varepsilon \ge 0$), and $\nu(f) \le \varepsilon$ for
every $\nu \in N$, then $\mu$ is $\varepsilon$-separated from $N$ via the identity
$|\nu|(f) = \nu(f) + 2\nu^-(f) \le \varepsilon + 2\|\nu^-\|$. -/
theorem IsEpsSeparated.of_continuous {μ : WeakSignedMeasure X}
    {N : Set (WeakSignedMeasure X)} {ε : ℝ} (hε : 0 ≤ ε)
    {f : X →ᵇ ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
      (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ))
      (fun x ↦ 1 - f x) ≤ ε)
    (hν : ∀ ν ∈ N, evalBCF ν f ≤ ε) :
    IsEpsSeparated μ N ε := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hf_meas : Measurable[TauCeti.baire X] (fun x ↦ f x) :=
    (⟨f, f.continuous⟩ : C(X, ℝ)).measurable_baire
  refine ⟨hε, fun x ↦ f x, hf_meas, hf_mem, hμ, fun ν hνN ↦ ?_⟩
  let σ := toSignedMeasureEquiv X ν
  let νp := σ.toJordanDecomposition.posPart
  let νn := σ.toJordanDecomposition.negPart
  have hp : Integrable (fun x ↦ f x) νp := integrable_bcf_of_isFiniteMeasure νp f
  have hn : Integrable (fun x ↦ f x) νn := integrable_bcf_of_isFiniteMeasure νn f
  have htv : (∫ x, f x ∂σ.totalVariation) = (∫ x, f x ∂νp) + ∫ x, f x ∂νn := by
    change (∫ x, f x ∂(νp + νn)) = _
    exact integral_add_measure hp hn
  have heval : evalBCF ν f = (∫ x, f x ∂νp) - ∫ x, f x ∂νn := rfl
  have hneg_le : (∫ x, f x ∂νn) ≤ νn.real Set.univ := by
    calc ∫ x, f x ∂νn
        ≤ ∫ _ : X, (1 : ℝ) ∂νn :=
          integral_mono hn (integrable_const 1) fun x ↦ (hf_mem x).2
      _ = νn.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]
  have hnorm_eq :
      @SignedMeasure.radonNorm X (TauCeti.baire X) νn.toSignedMeasure = νn.real Set.univ :=
    radonNorm_toSignedMeasure_eq_real_univ νn
  have hν_le : evalBCF ν f ≤ ε := hν ν hνN
  linarith

/-- If $\mu$ is $0$-separated from $N$, then $\mu$ sits on the Baire set $B = \{x \mid f(x) = 1\}$
of a witnessing function $f : X \to [0, 1]$, and $|\nu|(B) \le 2\|\nu^-\|$ for every
$\nu \in N$. -/
theorem sitsOn_of_isEpsSeparated_zero {μ : WeakSignedMeasure X}
    {N : Set (WeakSignedMeasure X)} (h : IsEpsSeparated μ N 0) :
    ∃ B : Set X, MeasurableSet[TauCeti.baire X] B ∧
      SitsOn (toSignedMeasureEquiv X μ) B ∧
      ∀ ν ∈ N,
        (@SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X ν)).real B ≤
          2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
            (@JordanDecomposition.negPart X (TauCeti.baire X)
              (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
                (toSignedMeasureEquiv X ν))).toSignedMeasure) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rcases h with ⟨-, f, hf_meas, hf_mem, hμ, hν⟩
  let B : Set X := {x | f x = 1}
  have hB_meas : MeasurableSet B := hf_meas (measurableSet_singleton (1 : ℝ))
  refine ⟨B, hB_meas, ?_, ?_⟩
  · rw [sitsOn_iff_totalVariation_compl]
    refine ⟨hB_meas, ?_⟩
    let ρ := (toSignedMeasureEquiv X μ).totalVariation
    have h1f_meas : Measurable (fun x ↦ 1 - f x) := measurable_const.sub hf_meas
    have h1f_mem : ∀ x, 1 - f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨sub_nonneg.mpr (hf_mem x).2, sub_le_self 1 (hf_mem x).1⟩
    have h1f_int : Integrable (fun x ↦ 1 - f x) ρ :=
      integrable_of_measurable_Icc ρ h1f_meas h1f_mem
    have hint_nonneg : 0 ≤ ∫ x, (1 - f x) ∂ρ :=
      integral_nonneg fun x ↦ (h1f_mem x).1
    have hint_zero : (∫ x, (1 - f x) ∂ρ) = 0 := le_antisymm hμ hint_nonneg
    have hae : (fun x ↦ 1 - f x) =ᵐ[ρ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ (h1f_mem x).1) h1f_int).mp hint_zero
    have hset : Bᶜ = {x | ¬(1 - f x = 0)} := by
      ext x
      change ¬f x = 1 ↔ ¬1 - f x = 0
      exact not_congr ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
    change ρ Bᶜ = 0
    rw [hset]
    exact mem_ae_iff.mp hae
  · intro ν hνN
    let τ := (toSignedMeasureEquiv X ν).totalVariation
    have hf_int : Integrable f τ := integrable_of_measurable_Icc τ hf_meas hf_mem
    have hind_int : Integrable (B.indicator (1 : X → ℝ)) τ :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    have hind_le : ∀ x, B.indicator (1 : X → ℝ) x ≤ f x := fun x ↦ by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx, Pi.one_apply, hx]
      · rw [indicator_of_notMem hx]
        exact (hf_mem x).1
    calc τ.real B
        = ∫ x, B.indicator (1 : X → ℝ) x ∂τ := (integral_indicator_one hB_meas).symm
      _ ≤ ∫ x, f x ∂τ := integral_mono hind_int hf_int hind_le
      _ ≤ 0 + 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
            (toSignedMeasureEquiv X ν).toJordanDecomposition.negPart.toSignedMeasure) :=
          hν ν hνN
      _ = 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
            (toSignedMeasureEquiv X ν).toJordanDecomposition.negPart.toSignedMeasure) :=
          zero_add _

/-! ### 2. Increasing-union stability via $L^2(|\mu|)$ weak compactness and Mazur's lemma -/

private lemma coeFn_finset_sum_smul_ae {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    (s : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Lp ℝ 2 ρ) (f : ℕ → α → ℝ)
    (hv : ∀ r ∈ s, (v r : α → ℝ) =ᵐ[ρ] f r) :
    ((∑ r ∈ s, c r • v r : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ] fun x ↦ ∑ r ∈ s, c r * f r x := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 ρ
  | insert a s ha ih =>
    have hva : (v a : α → ℝ) =ᵐ[ρ] f a := hv a (Finset.mem_insert_self a s)
    have hvs : ∀ r ∈ s, (v r : α → ℝ) =ᵐ[ρ] f r :=
      fun r hr ↦ hv r (Finset.mem_insert_of_mem hr)
    have hsmul : ((c a • v a : Lp ℝ 2 ρ) : α → ℝ) =ᵐ[ρ] fun x ↦ c a * f a x := by
      filter_upwards [Lp.coeFn_smul (c a) (v a), hva] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ r ∈ s, c r • v r), hsmul, ih hvs]
      with x hx_add hx_a hx_s
    rw [hx_add, Pi.add_apply, hx_a, hx_s, Finset.sum_insert ha]

private lemma memLp_two_and_norm_le_of_Icc {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsFiniteMeasure ρ] {f : α → ℝ}
    (hf_meas : Measurable f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ h : MemLp f 2 ρ, ‖h.toLp f‖ ≤ ((ρ Set.univ) ^ (2 : ℝ)⁻¹).toReal := by
  have hbound : ∀ᵐ x ∂ρ, ‖f x‖ ≤ (1 : ℝ) := ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem x).1]
    exact (hf_mem x).2
  have hmem : MemLp f 2 ρ := MemLp.of_bound hf_meas.aestronglyMeasurable 1 hbound
  refine ⟨hmem, ?_⟩
  rw [Lp.norm_toLp]
  have he : eLpNorm f 2 ρ ≤ (ρ Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal 1 :=
    eLpNorm_le_of_ae_bound hf_meas.aestronglyMeasurable hbound
  simp only [ENNReal.toReal_ofNat, ENNReal.ofReal_one, mul_one] at he
  have hfin : (ρ Set.univ) ^ (2 : ℝ)⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ρ Set.univ)
  exact ENNReal.toReal_mono hfin he

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ r ∈ s, Integrable (f r) ρ) :
    (∫ x, (∑ r ∈ s, f r x) ∂ρ) = ∑ r ∈ s, ∫ x, f r x ∂ρ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ r ∈ s, f r x) ρ ∧
      (∫ x, (∑ r ∈ s, f r x) ∂ρ) = ∑ r ∈ s, ∫ x, f r x ∂ρ from h.2
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    have ha_int : Integrable (f a) ρ := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Stability of $\varepsilon$-separation under countable increasing unions: if
$N_0 \subseteq N_1 \subseteq \cdots \subseteq \mathcal{M}_s(X)$, $\varepsilon_i \ge 0$ is bounded
above (so $\limsup_{i \to \infty} \varepsilon_i < \infty$ in $\mathbb{R}$), and
$\mu \in \mathcal{M}_s(X)$ is $\varepsilon_i$-separated from $N_i$ for every $i$, then $\mu$ is
$(\limsup_{i \to \infty} \varepsilon_i)$-separated from $\bigcup_i N_i$. -/
theorem lemma_s1 {N : ℕ → Set (WeakSignedMeasure X)} (hN_mono : Monotone N)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ i, 0 ≤ ε i)
    (hε_bdd : BddAbove (Set.range ε))
    {μ : WeakSignedMeasure X}
    (hsep : ∀ i, IsEpsSeparated μ (N i) (ε i)) :
    IsEpsSeparated μ (⋃ i, N i) (Filter.limsup ε Filter.atTop) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨Cε, hCε⟩ := hε_bdd
  have hε_isBdd : Filter.IsBoundedUnder (· ≤ ·) atTop ε :=
    Filter.isBoundedUnder_of ⟨Cε, fun i ↦ hCε (mem_range_self i)⟩
  have hε_lim_nonneg : 0 ≤ Filter.limsup ε atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hε_nonneg) hε_isBdd
  choose f hf_meas hf_mem hf_μ hf_ν using fun i ↦ (hsep i).2
  let ρ : Measure X := (toSignedMeasureEquiv X μ).totalVariation
  -- Embed `f i` into `L²(|μ|)` inside a fixed closed ball.
  let R : ℝ := ((ρ Set.univ) ^ (2 : ℝ)⁻¹).toReal
  choose hmem hnorm_le using fun i ↦ memLp_two_and_norm_le_of_Icc ρ (hf_meas i) (hf_mem i)
  let u : ℕ → Lp ℝ 2 ρ := fun i ↦ (hmem i).toLp (f i)
  have hu_ball : ∀ i, u i ∈ Metric.closedBall (0 : Lp ℝ 2 ρ) R := fun i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le i
  -- Extract a weakly convergent subsequence in the Hilbert space `L²(|μ|)`.
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 ρ)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hK_compact : IsCompact (toWeakSpace ℝ (Lp ℝ 2 ρ) '' Metric.closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 R
  obtain ⟨u_lim, φ, hφ, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (by rwa [hK_compact.isClosed.closure_eq]) hu_ball
  -- Apply Mazur's lemma to obtain norm-convergent finite convex combinations from tails.
  obtain ⟨s, w, hw_nonneg, hw_sum, h_mazur⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  let G : ℕ → Lp ℝ 2 ρ := fun j ↦ ∑ r ∈ s j, w j r • u (φ (j + r))
  let g : ℕ → X → ℝ := fun j x ↦ ∑ r ∈ s j, w j r * f (φ (j + r)) x
  have hG_ae_eq : ∀ j, (G j : X → ℝ) =ᵐ[ρ] g j := fun j ↦
    coeFn_finset_sum_smul_ae (s j) (w j) (fun r ↦ u (φ (j + r))) (fun r ↦ f (φ (j + r)))
      fun r _ ↦ MemLp.coeFn_toLp (hmem (φ (j + r)))
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    Finset.measurable_sum (s j) fun r _ ↦ measurable_const.mul (hf_meas (φ (j + r)))
  have hg_mem : ∀ j x, g j x ∈ Set.Icc (0 : ℝ) 1 := fun j x ↦ by
    refine ⟨Finset.sum_nonneg fun r hr ↦ mul_nonneg (hw_nonneg j r hr) (hf_mem _ x).1, ?_⟩
    calc ∑ r ∈ s j, w j r * f (φ (j + r)) x
        ≤ ∑ r ∈ s j, w j r * 1 :=
          Finset.sum_le_sum fun r hr ↦
            mul_le_mul_of_nonneg_left (hf_mem _ x).2 (hw_nonneg j r hr)
      _ = 1 := by simp [hw_sum j]
  -- Extract a subsequence `g (jk k)` converging `|μ|`-almost everywhere.
  have htend_meas : TendstoInMeasure ρ (fun j ↦ (G j : X → ℝ)) atTop (u_lim : X → ℝ) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_Lp h_mazur
  obtain ⟨jk, hjk, hG_subseq_ae⟩ := htend_meas.exists_seq_tendsto_ae
  have hg_subseq_ae : ∀ᵐ x ∂ρ, Tendsto (fun k ↦ g (jk k) x) atTop (𝓝 ((u_lim : X → ℝ) x)) := by
    have hall_eq : ∀ᵐ x ∂ρ, ∀ k : ℕ, (G (jk k) : X → ℝ) x = g (jk k) x :=
      ae_all_iff.mpr fun k ↦ hG_ae_eq (jk k)
    filter_upwards [hG_subseq_ae, hall_eq] with x hx_tend hx_eq
    simpa only [hx_eq] using hx_tend
  -- Set `E := {x | CauchySeq (fun k ↦ g (jk k) x)}`, `h_k := E.indicator (g (jk k))`, and `f_lim`.
  let E : Set X := {x | CauchySeq (fun k ↦ g (jk k) x)}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = {x | ∃ c : ℝ, Tendsto (fun k ↦ g (jk k) x) atTop (𝓝 c)} :=
      Set.ext fun _ ↦ ⟨cauchySeq_tendsto_of_complete, fun ⟨_, hc⟩ ↦ hc.cauchySeq⟩
    rw [hE_eq]
    exact MeasureTheory.measurableSet_exists_tendsto fun k ↦ hg_meas (jk k)
  let h : ℕ → X → ℝ := fun k ↦ E.indicator (g (jk k))
  have hh_meas : ∀ k, Measurable (h k) := fun k ↦ (hg_meas (jk k)).indicator hE_meas
  have hh_mem : ∀ k x, h k x ∈ Set.Icc (0 : ℝ) 1 := fun k x ↦ by
    by_cases hx : x ∈ E
    · simpa [h, hx] using hg_mem (jk k) x
    · simp [h, hx]
  let f_lim : X → ℝ := fun x ↦ limUnder atTop (fun k ↦ h k x)
  have htend_h : ∀ x : X, Tendsto (fun k ↦ h k x) atTop (𝓝 (f_lim x)) := fun x ↦ by
    by_cases hx : x ∈ E
    · obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hx
      have hc' : Tendsto (fun k ↦ h k x) atTop (𝓝 c) := by
        simpa only [h, indicator_of_mem hx] using hc
      simpa only [f_lim, hc'.limUnder_eq] using hc'
    · have h0 : Tendsto (fun k ↦ h k x) atTop (𝓝 (0 : ℝ)) := by
        simpa only [h, indicator_of_notMem hx] using tendsto_const_nhds
      simpa only [f_lim, h0.limUnder_eq] using h0
  have hf_lim_meas : Measurable f_lim :=
    measurable_of_tendsto_metrizable hh_meas (tendsto_pi_nhds.mpr htend_h)
  have hf_lim_mem : ∀ x, f_lim x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    isClosed_Icc.mem_of_tendsto (htend_h x) (Filter.Eventually.of_forall fun k ↦ hh_mem k x)
  refine ⟨hε_lim_nonneg, f_lim, hf_lim_meas, hf_lim_mem, ?_, ?_⟩
  · -- Bound `∫ (1 - f_lim) d|μ| ≤ limsup ε atTop`.
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev_lt : ∀ᶠ i in atTop, ε i < Filter.limsup ε atTop + δ :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hε_isBdd
    obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp hev_lt
    have hg_int_μ : ∀ j ≥ I, (∫ x, (1 - g j x) ∂ρ) ≤ Filter.limsup ε atTop + δ := by
      intro j hj
      have h1g_eq : (fun x ↦ 1 - g j x) =
          fun x ↦ ∑ r ∈ s j, w j r * (1 - f (φ (j + r)) x) := by
        ext x
        simp only [g, mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum j]
      rw [h1g_eq, integral_finset_sum_real ρ (s j) _ fun r _ ↦ ?_]
      · calc ∑ r ∈ s j, ∫ x, w j r * (1 - f (φ (j + r)) x) ∂ρ
            = ∑ r ∈ s j, w j r * ∫ x, (1 - f (φ (j + r)) x) ∂ρ :=
              Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
          _ ≤ ∑ r ∈ s j, w j r * (Filter.limsup ε atTop + δ) := by
              refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (hw_nonneg j r hr)
              have hi_ge : I ≤ φ (j + r) :=
                (hj.trans (Nat.le_add_right j r)).trans (hφ.id_le _)
              exact (hf_μ (φ (j + r))).trans (hI _ hi_ge).le
          _ = Filter.limsup ε atTop + δ := by
              rw [← Finset.sum_mul, hw_sum j, one_mul]
      · exact (integrable_of_measurable_Icc ρ (measurable_const.sub (hf_meas _)) fun x ↦
          ⟨sub_nonneg.mpr (hf_mem _ x).2, sub_le_self 1 (hf_mem _ x).1⟩).const_mul _
    have htend_1g_ae : ∀ᵐ x ∂ρ, Tendsto (fun k ↦ 1 - g (jk k) x) atTop (𝓝 (1 - f_lim x)) := by
      filter_upwards [hg_subseq_ae] with x hx_tend
      have hxE : x ∈ E := hx_tend.cauchySeq
      have hgh : Tendsto (fun k ↦ g (jk k) x) atTop (𝓝 (f_lim x)) := by
        simpa only [h, indicator_of_mem hxE] using htend_h x
      exact tendsto_const_nhds.sub hgh
    have htend_int_μ : Tendsto (fun k ↦ ∫ x, (1 - g (jk k) x) ∂ρ) atTop
        (𝓝 (∫ x, (1 - f_lim x) ∂ρ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_const.sub (hg_meas (jk k))).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ ae_of_all _ fun x ↦ ?_) htend_1g_ae
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hg_mem (jk k) x).2)]
      exact sub_le_self 1 (hg_mem (jk k) x).1
    refine le_of_tendsto htend_int_μ (Filter.eventually_atTop.mpr ⟨I, fun k hk ↦ ?_⟩)
    exact hg_int_μ (jk k) (hk.trans (hjk.id_le k))
  · -- Bound `∫ f_lim d|ν| ≤ limsup ε atTop + 2 * ‖ν⁻‖` for every `ν ∈ ⋃ i, N i`.
    intro ν hν_union
    obtain ⟨i₀, hν_i₀⟩ := mem_iUnion.mp hν_union
    let τ : Measure X := (toSignedMeasureEquiv X ν).totalVariation
    let M : ℝ := 2 * (@SignedMeasure.radonNorm X (TauCeti.baire X)
      (toSignedMeasureEquiv X ν).toJordanDecomposition.negPart.toSignedMeasure)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev_lt : ∀ᶠ i in atTop, ε i < Filter.limsup ε atTop + δ :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hε_isBdd
    obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp hev_lt
    let J := max I i₀
    have hh_int_ν : ∀ k ≥ J, (∫ x, h k x ∂τ) ≤ (Filter.limsup ε atTop + M) + δ := by
      intro k hk
      have hjk_ge : J ≤ jk k := hk.trans (hjk.id_le k)
      have hhk_le_g : (∫ x, h k x ∂τ) ≤ ∫ x, g (jk k) x ∂τ := by
        refine integral_mono (integrable_of_measurable_Icc τ (hh_meas k) (hh_mem k))
          (integrable_of_measurable_Icc τ (hg_meas (jk k)) (hg_mem (jk k))) fun x ↦ ?_
        by_cases hx : x ∈ E
        · simp [h, hx]
        · simp [h, hx, (hg_mem (jk k) x).1]
      refine hhk_le_g.trans ?_
      change (∫ x, ∑ r ∈ s (jk k), w (jk k) r * f (φ (jk k + r)) x ∂τ) ≤ _
      rw [integral_finset_sum_real τ (s (jk k)) _ fun r _ ↦
        (integrable_of_measurable_Icc τ (hf_meas _) (hf_mem _)).const_mul _]
      calc ∑ r ∈ s (jk k), ∫ x, w (jk k) r * f (φ (jk k + r)) x ∂τ
          = ∑ r ∈ s (jk k), w (jk k) r * ∫ x, f (φ (jk k + r)) x ∂τ :=
            Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
        _ ≤ ∑ r ∈ s (jk k), w (jk k) r * ((Filter.limsup ε atTop + M) + δ) := by
            refine Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left ?_ (hw_nonneg (jk k) r hr)
            have hi_J : J ≤ φ (jk k + r) :=
              (hjk_ge.trans (Nat.le_add_right _ r)).trans (hφ.id_le _)
            have hi_I : I ≤ φ (jk k + r) := (le_max_left I i₀).trans hi_J
            have hi_i₀ : i₀ ≤ φ (jk k + r) := (le_max_right I i₀).trans hi_J
            have hν_mem : ν ∈ N (φ (jk k + r)) := hN_mono hi_i₀ hν_i₀
            have h1 : (∫ x, f (φ (jk k + r)) x ∂τ) ≤ ε (φ (jk k + r)) + M :=
              hf_ν (φ (jk k + r)) ν hν_mem
            have h2 : ε (φ (jk k + r)) ≤ Filter.limsup ε atTop + δ := (hI _ hi_I).le
            linarith
        _ = (Filter.limsup ε atTop + M) + δ := by
            rw [← Finset.sum_mul, hw_sum (jk k), one_mul]
    have htend_int_ν : Tendsto (fun k ↦ ∫ x, h k x ∂τ) atTop (𝓝 (∫ x, f_lim x ∂τ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hh_meas k).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ htend_h)
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_mem k x).1]
      exact (hh_mem k x).2
    exact le_of_tendsto htend_int_ν (Filter.eventually_atTop.mpr ⟨J, hh_int_ν⟩)

end EpsSeparated

end Papers.arxiv_2609_36306
