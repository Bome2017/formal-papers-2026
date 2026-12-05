module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import PaperLib.Probability.MarkovProcess.NonreversibleVarentropy
public import Papers.arxiv_2609_28518.Defs

/-!
# Graph Lipschitz Seminorms, Relaxation Time, Bakry–Émery Curvature, and Cutoff Predicates

Spectral, Dirichlet-form, curvature, and mixing-cutoff foundations for finite irreducible Markov
chains without symmetric transition support: finite supremum-norm bridges (`supNorm_eq_ite_sup'`),
directed graph Lipschitz seminorm (`graphLipNorm`), variational relaxation time and its spectral-gap
inverse identity and universal $1/2$ lower bound (`relaxationTime`,
`relaxationTime_eq_inv_spectralGap`, `one_half_le_relaxationTime`), zero-pinned expansion of the
iterated carré du champ (`two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero`), discrete
Bakry–Émery curvature (`bakryEmeryCurvature`, `bakryEmeryCurvature_nonneg_iff`), and continuous-time
and discrete-time mixing-time cutoff predicates (`HasMixingCutoff`, `HasDiscreteMixingCutoff`).

## Main declarations

* `Papers.arxiv_2609_28518.abs_le_supNorm_of_finite`,
  `Papers.arxiv_2609_28518.supNorm_le_iff`,
  `Papers.arxiv_2609_28518.supNorm_eq_ite_sup'`,
  `Papers.arxiv_2609_28518.graphLipNorm`,
  `Papers.arxiv_2609_28518.two_mul_markovCarreDuChamp_le_sq_graphLipNorm`,
  `Papers.arxiv_2609_28518.two_mul_dirichletEnergy_le_sq_graphLipNorm`.
* `Papers.arxiv_2609_28518.relaxationTime`,
  `Papers.arxiv_2609_28518.spectralGap_pos_of_isIrreducible`,
  `Papers.arxiv_2609_28518.relaxationTime_eq_inv_spectralGap`,
  `Papers.arxiv_2609_28518.stationaryVar_le_relaxationTime_mul_dirichletEnergy`,
  `Papers.arxiv_2609_28518.one_half_le_relaxationTime`.
* `Papers.arxiv_2609_28518.two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_mul_markovCarreDuChamp_le`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_nonneg_iff`.
* `Papers.arxiv_2609_28518.HasMixingCutoff`,
  `Papers.arxiv_2609_28518.HasDiscreteMixingCutoff`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 1.1
  (`\label{subsec:framework}`, lines 142–238):
  * `\label{eq:def-relax}`: `relaxationTime`, `relaxationTime_eq_inv_spectralGap`,
    `stationaryVar_le_relaxationTime_mul_dirichletEnergy`.
  * Bakry–Émery curvature $\mathrm{BE}(\mathcal{X}, P)$ and cutoff predicates:
    `bakryEmeryCurvature`, `bakryEmeryCurvature_nonneg_iff`, `HasMixingCutoff`,
    `HasDiscreteMixingCutoff`.
* `cutoff_asym_arXiv-v1.tex`, Section 2.1–2.2
  (`\label{subsec:varentropy}`, lines 273–277, 532–534):
  `graphLipNorm`, `supNorm_eq_ite_sup'`, `two_mul_markovCarreDuChamp_le_sq_graphLipNorm`,
  `two_mul_dirichletEnergy_le_sq_graphLipNorm`.
* `cutoff_asym_arXiv-v1.tex`, Section 2.3
  (`\label{subsec:cutoff}`, lines 570–586):
  * `\label{lem:trel-lower}`: `one_half_le_relaxationTime`,
    `dirichletEnergy_le_two_mul_stationaryVar`.
* `cutoff_asym_arXiv-v1.tex`, Section 3.1
  (`\label{sec:example}`, lines 968–1015):
  * `\label{lem:gamma2-formula}`: `two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. Graph Lipschitz seminorm, finite sup-norm bridges, and relaxation time -/

section SupNormFinite
variable {X : Type*} [Finite X]

/-- Pointwise bound `|f x| ≤ supNorm f` on any finite type `X`. -/
theorem abs_le_supNorm_of_finite (f : X → ℝ) (x : X) : |f x| ≤ supNorm f :=
  abs_le_supNorm (Set.toFinite _).bddAbove x

/-- Boundedness characterization `supNorm f ≤ C ↔ ∀ x, |f x| ≤ C` for `0 ≤ C` on a finite type. -/
theorem supNorm_le_iff {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    supNorm f ≤ C ↔ ∀ x : X, |f x| ≤ C :=
  ⟨fun h x ↦ (abs_le_supNorm_of_finite f x).trans h, supNorm_le_of_nonneg hC⟩

end SupNormFinite

section SupNormFintype
variable {X : Type*} [Fintype X]

/-- Finite `Finset.sup'` representation of `ProbabilityTheory.supNorm` on a finite type `X`. -/
theorem supNorm_eq_ite_sup' (f : X → ℝ) :
    supNorm f = if h : (Finset.univ : Finset X).Nonempty then
      Finset.univ.sup' h (fun x ↦ |f x|) else 0 := by
  by_cases hX : Nonempty X
  · have huniv : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
    rw [dite_eq_left huniv]
    exact le_antisymm (supNorm_le_of_forall_abs_le fun x ↦
      Finset.le_sup' (fun y : X ↦ |f y|) (Finset.mem_univ x))
      (Finset.sup'_le huniv _ fun x _ ↦ abs_le_supNorm_of_finite f x)
  · have : IsEmpty X := not_nonempty_iff.mp hX
    rw [dite_eq_right (by simp), supNorm_of_isEmpty]

/-- On a nonempty finite type `X`, `supNorm f` equals `Finset.univ.sup' _ (fun x ↦ |f x|)`. -/
theorem supNorm_eq_sup' [Nonempty X] (f : X → ℝ) :
    supNorm f = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|) := by
  rw [supNorm_eq_ite_sup', dite_eq_left Finset.univ_nonempty]

end SupNormFintype

section GraphLipNorm
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Directed graph Lipschitz seminorm
$\|f\|_{\mathrm{Lip}} = \max\{|f(u) - f(v)| \mid d_P(u \to v) \le 1\}$ of an observable
`f : X → ℝ` with respect to a transition kernel `κ` (defaulting to `0` when `X` is empty). -/
def graphLipNorm (κ : Kernel X X) (f : X → ℝ) : ℝ :=
  let s := Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 ≤ 1)
  if h : s.Nonempty then s.sup' h (fun p ↦ |f p.1 - f p.2|) else 0

/-- Definitional unfolding of `graphLipNorm`. -/
lemma graphLipNorm_def (κ : Kernel X X) (f : X → ℝ) :
    graphLipNorm κ f =
      if h : (Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 ≤ 1)).Nonempty then
        (Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 ≤ 1)).sup' h
          (fun p ↦ |f p.1 - f p.2|)
      else 0 := by rfl

/-- Nonnegativity of `graphLipNorm`. -/
theorem graphLipNorm_nonneg (κ : Kernel X X) (f : X → ℝ) : 0 ≤ graphLipNorm κ f := by
  rw [graphLipNorm_def]; split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    exact (abs_nonneg _).trans (Finset.le_sup' (fun q : X × X ↦ |f q.1 - f q.2|) hp)
  · exact le_rfl

/-- Whenever `directedDist κ u v ≤ 1`, `|f u - f v| ≤ graphLipNorm κ f`. -/
theorem abs_sub_le_graphLipNorm {κ : Kernel X X} (f : X → ℝ) {u v : X}
    (huv : directedDist κ u v ≤ 1) : |f u - f v| ≤ graphLipNorm κ f := by
  have hmem : (u, v) ∈ Finset.univ.filter (fun p : X × X ↦ directedDist κ p.1 p.2 ≤ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  rw [graphLipNorm_def, dite_eq_left ⟨(u, v), hmem⟩]
  exact Finset.le_sup' (fun p : X × X ↦ |f p.1 - f p.2|) hmem

/-- Upper-bound characterization `graphLipNorm κ f ≤ C ↔ ∀ u v, directedDist κ u v ≤ 1 →
|f u - f v| ≤ C` for `0 ≤ C`. -/
theorem graphLipNorm_le_iff {κ : Kernel X X} {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    graphLipNorm κ f ≤ C ↔ ∀ u v : X, directedDist κ u v ≤ 1 → |f u - f v| ≤ C := by
  refine ⟨fun h u v huv ↦ (abs_sub_le_graphLipNorm f huv).trans h, fun h ↦ ?_⟩
  rw [graphLipNorm_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun p hp ↦ h p.1 p.2 (Finset.mem_filter.mp hp).2
  · exact hC

/-- Whenever `0 < (κ u).real {v}`, `|f u - f v| ≤ graphLipNorm κ f`. -/
theorem abs_sub_le_graphLipNorm_of_pos {κ : Kernel X X} (f : X → ℝ) {u v : X}
    (hpos : 0 < (κ u).real {v}) : |f u - f v| ≤ graphLipNorm κ f :=
  abs_sub_le_graphLipNorm f
    (directedDist_le_of_pow_pos (k := 1) (by simpa only [pow_one] using hpos))

end GraphLipNorm

section RelaxationTimeDef
variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Variational relaxation time
$t_{\mathrm{rel}} = \sup\{\mathrm{Var}_\pi(f) / \mathcal{E}_{\kappa, \pi}(f) \mid
\mathcal{E}_{\kappa, \pi}(f) > 0\}$ of a finite-state Markov kernel `κ` with respect to `π`. -/
def relaxationTime (κ : Kernel X X) (π : Measure X) : ℝ :=
  sSup ((fun f : X → ℝ ↦ stationaryVar π f / κ.dirichletEnergy π f) ''
    {f : X → ℝ | 0 < κ.dirichletEnergy π f})

/-- Definitional unfolding of `relaxationTime`. -/
lemma relaxationTime_def (κ : Kernel X X) (π : Measure X) :
    relaxationTime κ π =
      sSup ((fun f : X → ℝ ↦ stationaryVar π f / κ.dirichletEnergy π f) ''
        {f : X → ℝ | 0 < κ.dirichletEnergy π f}) := by rfl

end RelaxationTimeDef

section GraphLipEnergyAndRelaxation
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Criterion bounding `graphLipNorm κ f` from unit-distance transitions `d_P(u → v) = 1` alone
on an irreducible finite kernel. -/
theorem graphLipNorm_le_of_forall_directedDist_eq_one {κ : Kernel X X} [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : X, directedDist κ u v = 1 → |f u - f v| ≤ C) :
    graphLipNorm κ f ≤ C := by
  rw [graphLipNorm_le_iff hC]
  intro u v huv
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp huv with h0 | h1
  · rw [(directedDist_eq_zero_iff κ u v).mp h0, sub_self, abs_zero]; exact hC
  · exact h u v h1

/-- Pointwise carré du champ bound $2\,\Gamma_\kappa(f, f)(x) \le \|f\|_{\mathrm{Lip}}^2$ for any
Markov kernel on a finite discrete state space. -/
theorem two_mul_markovCarreDuChamp_le_sq_graphLipNorm (κ : Kernel X X) [IsMarkovKernel κ]
    (f : X → ℝ) (x : X) :
    2 * markovCarreDuChamp κ f f x ≤ (graphLipNorm κ f) ^ 2 := by
  rw [two_mul_markovCarreDuChamp_self_eq_integral_sq κ Integrable.of_finite Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  calc ∑ y : X, (κ x).real {y} • (f y - f x) ^ 2
      = ∑ y : X, (κ x).real {y} * (f y - f x) ^ 2 := by simp_rw [smul_eq_mul]
    _ ≤ ∑ y : X, (κ x).real {y} * (graphLipNorm κ f) ^ 2 := Finset.sum_le_sum fun y _ ↦ by
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := κ x) (s := {y})) with h0 | hpos
        · simp [← h0]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          rw [← sq_abs (f y - f x), abs_sub_comm]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_graphLipNorm_of_pos f hpos) 2
    _ = (∑ y : X, (κ x).real {y}) * (graphLipNorm κ f) ^ 2 := (Finset.sum_mul ..).symm
    _ = (graphLipNorm κ f) ^ 2 := by
        rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]

/-- Under `κ`-invariance of `π`, $\mathcal{E}_{\kappa, \pi}(f) =
\sum_{x \in X} \pi_{\mathbb{R}}(\{x\})\,\Gamma_\kappa(f, f)(x)$. -/
theorem dirichletEnergy_eq_sum_markovCarreDuChamp {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : X → ℝ) :
    κ.dirichletEnergy π f = ∑ x : X, π.real {x} * markovCarreDuChamp κ f f x := by
  rw [hπ.dirichletEnergy_eq_half_sum_sq_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h2 := two_mul_markovCarreDuChamp_self_eq_integral_sq κ (x := x) (f := f)
    Integrable.of_finite Integrable.of_finite
  rw [integral_fintype Integrable.of_finite] at h2
  have hsum : ∑ y : X, (κ x).real {y} * (f x - f y) ^ 2 = 2 * markovCarreDuChamp κ f f x := by
    rw [h2]; exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, sub_sq_comm]
  calc (1 / 2 : ℝ) * ∑ y : X, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2
      = (1 / 2 : ℝ) * (π.real {x} * ∑ y : X, (κ x).real {y} * (f x - f y) ^ 2) :=
        congrArg ((1 / 2 : ℝ) * ·) (by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = π.real {x} * markovCarreDuChamp κ f f x := by rw [hsum]; ring

/-- Global Dirichlet energy Lipschitz bound
$2\,\mathcal{E}_{\kappa, \pi}(f) \le \|f\|_{\mathrm{Lip}}^2$ for an invariant probability measure
`π`. -/
theorem two_mul_dirichletEnergy_le_sq_graphLipNorm {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : X → ℝ) :
    2 * κ.dirichletEnergy π f ≤ (graphLipNorm κ f) ^ 2 := by
  rw [dirichletEnergy_eq_sum_markovCarreDuChamp hπ f, Finset.mul_sum]
  calc ∑ x : X, 2 * (π.real {x} * markovCarreDuChamp κ f f x)
      = ∑ x : X, π.real {x} * (2 * markovCarreDuChamp κ f f x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ x : X, π.real {x} * (graphLipNorm κ f) ^ 2 := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (two_mul_markovCarreDuChamp_le_sq_graphLipNorm κ f x)
          measureReal_nonneg
    _ = (∑ x : X, π.real {x}) * (graphLipNorm κ f) ^ 2 := (Finset.sum_mul ..).symm
    _ = (graphLipNorm κ f) ^ 2 := by
        rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]

/-- Universal upper bound $\mathcal{E}_{\kappa, \pi}(f) \le 2\,\mathrm{Var}_\pi(f)$ for any
`κ`-invariant probability measure `π`. -/
theorem dirichletEnergy_le_two_mul_stationaryVar {κ : Kernel X X} [IsMarkovKernel κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : X → ℝ) :
    κ.dirichletEnergy π f ≤ 2 * stationaryVar π f := by
  obtain ⟨-, hg_var, -, hE⟩ := hπ.center_stationaryVar_and_energy f
  set g := fun x ↦ f x - stationaryMean π f
  have hnn := stationaryInner_self_nonneg π (g + markovStepOp κ g)
  rw [stationaryInner_add_left, stationaryInner_add_right, stationaryInner_add_right,
    stationaryInner_comm π g (markovStepOp κ g)] at hnn
  linarith [hπ.stationaryInner_markovStepOp_self_le g]

/-- On a finite irreducible Markov chain with invariant probability measure `π`,
`0 < κ.dirichletEnergy π f` holds if and only if `0 < stationaryVar π f`. -/
theorem dirichletEnergy_pos_iff_stationaryVar_pos {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (f : X → ℝ) : 0 < κ.dirichletEnergy π f ↔ 0 < stationaryVar π f := by
  refine ⟨fun hE ↦ by linarith [dirichletEnergy_le_two_mul_stationaryVar hπ f], fun hV ↦ ?_⟩
  by_contra hle
  have hE0 := le_antisymm (not_lt.mp hle) (hπ.dirichletEnergy_nonneg f)
  rw [hπ.dirichletEnergy_eq_half_sum_sq_sub] at hE0
  have hsum0 : ∑ x : X, ∑ y : X, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2 = 0 := by linarith
  have hterm0 : ∀ x y : X, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2 = 0 := fun x y ↦ by
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)).mp hsum0
      x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)).mp hx0
      y (Finset.mem_univ y)
  have hstep_eq : ∀ u v : X, directedDist κ u v = 1 → f u = f v := fun u v huv ↦ by
    obtain ⟨_, hpos⟩ := (directedDist_eq_one_iff κ u v).mp huv
    have hπu := real_singleton_pos_of_isIrreducible hπ u
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hterm0 u v)).resolve_left (mul_pos hπu hpos).ne'))
  have hconst_path : ∀ (n : ℕ) (p : Fin (n + 1) → X),
      (∀ i : Fin n, directedDist κ (p i.castSucc) (p i.succ) = 1) →
        f (p 0) = f (p (Fin.last n)) := by
    intro n; induction n with
    | zero => intro p _; simp [Fin.last_zero]
    | succ m ih =>
      intro p hp
      have hprev := ih (fun j : Fin (m + 1) ↦ p j.castSucc) (fun j ↦ by
        simpa only [Fin.succ_castSucc] using hp j.castSucc)
      simp only [Fin.castSucc_zero] at hprev
      exact hprev.trans (hstep_eq _ _ (by simpa only [Fin.succ_last] using hp (Fin.last m)))
  have hconst : ∀ x y : X, f x = f y := fun x y ↦ by
    obtain ⟨p, hp0, hpl, hpstep⟩ := exists_directedPath_of_directedDist κ x y
    simpa only [hp0, hpl] using hconst_path (directedDist κ x y) p hpstep
  rw [stationaryVar_eq_half_sum_sq_sub] at hV
  have hvar0 : (∑ x : X, ∑ y : X, π.real {x} * π.real {y} * (f x - f y) ^ 2) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by rw [hconst x y, sub_self]; ring
  rw [hvar0, mul_zero] at hV; exact lt_irrefl 0 hV

omit [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X] in
private lemma continuous_finset_sum_real {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_norm_dirichletEnergy_eq_spectralGap [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    ∃ g₀ : X → ℝ, stationaryMean π g₀ = 0 ∧ stationaryVar π g₀ = 1 ∧
      0 < κ.dirichletEnergy π g₀ ∧ κ.dirichletEnergy π g₀ = κ.spectralGap π := by
  classical
  let K : Set (X → ℝ) := {g : X → ℝ | stationaryMean π g = 0 ∧ stationaryVar π g = 1}
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  have hx₀_pos := real_singleton_pos_of_isIrreducible hπ x₀
  have hy₀_pos := real_singleton_pos_of_isIrreducible hπ y₀
  have hx₀_lt : π.real {x₀} < 1 := by
    have hpair : π.real {x₀} + π.real {y₀} ≤ ∑ z : X, π.real {z} := by
      rw [← Finset.sum_pair (f := fun z ↦ π.real {z}) hxy₀]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at hpair
    linarith
  have hind_var : 0 < stationaryVar π (({x₀} : Set X).indicator 1) := by
    rw [stationaryVar_indicator]; exact mul_pos hx₀_pos (sub_pos.mpr hx₀_lt)
  have hnorm_mem : ∀ f : X → ℝ, 0 < stationaryVar π f →
      (Real.sqrt (stationaryVar π f))⁻¹ • (fun x ↦ f x - stationaryMean π f) ∈ K := fun f hf ↦ by
    have hmean0 := (hπ.center_stationaryVar_and_energy f).1
    refine ⟨by rw [stationaryMean_smul, hmean0, mul_zero], ?_⟩
    rw [stationaryVar_smul, stationaryVar_sub_const, inv_pow, Real.sq_sqrt hf.le,
      inv_mul_cancel₀ hf.ne']
  have hK_ne : K.Nonempty := ⟨_, hnorm_mem _ hind_var⟩
  have hcont_mean : Continuous (stationaryMean π) := by
    rw [show stationaryMean π = fun g : X → ℝ ↦ ∑ x : X, π.real {x} * g x from
      funext fun g ↦ stationaryMean_def π g]
    exact continuous_finset_sum_real _ fun x _ ↦ continuous_const.mul (continuous_apply x)
  have hcont_var : Continuous (stationaryVar π) := by
    rw [show stationaryVar π = fun g : X → ℝ ↦
        ∑ x : X, π.real {x} * (g x - stationaryMean π g) ^ 2 from
      funext fun g ↦ stationaryVar_def π g]
    exact continuous_finset_sum_real _ fun x _ ↦
      continuous_const.mul (((continuous_apply x).sub hcont_mean).pow 2)
  have hcont_dir : Continuous (κ.dirichletEnergy π) := by
    rw [show κ.dirichletEnergy π = fun g : X → ℝ ↦
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π.real {x} * (κ x).real {y} * (g x - g y) ^ 2 from
      funext fun g ↦ hπ.dirichletEnergy_eq_half_sum_sq_sub g]
    exact continuous_const.mul (continuous_finset_sum_real _ fun x _ ↦
      continuous_finset_sum_real _ fun y _ ↦
        continuous_const.mul (((continuous_apply x).sub (continuous_apply y)).pow 2))
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun x : X ↦ π.real {x})
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦
      real_singleton_pos_of_isIrreducible hπ x
  have hK_closed : IsClosed K :=
    (isClosed_singleton.preimage hcont_mean).inter (isClosed_singleton.preimage hcont_var)
  have hK_sub : K ⊆ Metric.closedBall (0 : X → ℝ) (Real.sqrt (1 / m)) := by
    rintro g ⟨hg_mean, hg_var⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    have hx_le : m * (g x) ^ 2 ≤ 1 := calc
      m * (g x) ^ 2 ≤ π.real {x} * (g x - stationaryMean π g) ^ 2 := by
        rw [hg_mean, sub_zero]
        exact mul_le_mul_of_nonneg_right
          (Finset.inf'_le (fun y : X ↦ π.real {y}) (Finset.mem_univ x)) (sq_nonneg _)
      _ ≤ stationaryVar π g := by
        rw [stationaryVar_def]
        exact Finset.single_le_sum (f := fun y : X ↦ π.real {y} * (g y - stationaryMean π g) ^ 2)
          (fun y _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ x)
      _ = 1 := hg_var
    have hsq : |g x| ^ 2 ≤ 1 / m := by rw [sq_abs, le_div_iff₀ hm_pos, mul_comm]; exact hx_le
    simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs] using Real.sqrt_le_sqrt hsq
  have hK_compact := IsCompact.of_isClosed_subset (isCompact_closedBall 0 _) hK_closed hK_sub
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_dir.continuousOn
  have hg₀_pos : 0 < κ.dirichletEnergy π g₀ :=
    (dirichletEnergy_pos_iff_stationaryVar_pos hπ g₀).mpr (hg₀_mem.2 ▸ zero_lt_one)
  have hpoinc : κ.IsPoincareConstant π (κ.dirichletEnergy π g₀) := by
    rw [isPoincareConstant_iff]; intro f
    rcases eq_or_lt_of_le (stationaryVar_nonneg π f) with hf0 | hf_pos
    · rw [← hf0, mul_zero]; exact hπ.dirichletEnergy_nonneg f
    · have hle : κ.dirichletEnergy π g₀ ≤ κ.dirichletEnergy π _ := hg₀_min (hnorm_mem f hf_pos)
      rw [dirichletEnergy_smul, hπ.dirichletEnergy_sub_const, inv_pow,
        Real.sq_sqrt hf_pos.le] at hle
      exact (le_inv_mul_iff₀' hf_pos).mp hle
  have hgap_eq : κ.dirichletEnergy π g₀ = κ.spectralGap π := le_antisymm
    ((hπ.le_spectralGap_iff_isPoincareConstant ⟨_, hind_var⟩ _).mpr hpoinc)
    (by simpa only [hg₀_mem.2, mul_one] using hπ.isPoincareConstant_spectralGap g₀)
  exact ⟨g₀, hg₀_mem.1, hg₀_mem.2, hg₀_pos, hgap_eq⟩

/-- On a nontrivial finite irreducible Markov chain with invariant probability measure `π`, the
Poincaré spectral gap `κ.spectralGap π` is strictly positive. -/
theorem spectralGap_pos_of_isIrreducible [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 < κ.spectralGap π := by
  obtain ⟨g₀, -, -, hpos, heq⟩ := exists_norm_dirichletEnergy_eq_spectralGap hπ
  exact heq ▸ hpos

/-- On a nontrivial finite irreducible Markov chain with invariant probability measure `π`,
`relaxationTime κ π = (κ.spectralGap π)⁻¹`. -/
theorem relaxationTime_eq_inv_spectralGap [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    relaxationTime κ π = (κ.spectralGap π)⁻¹ := by
  obtain ⟨g₀, -, hg₀_var, hg₀_pos, hg₀_eq⟩ := exists_norm_dirichletEnergy_eq_spectralGap hπ
  have hγ_pos : 0 < κ.spectralGap π := hg₀_eq ▸ hg₀_pos
  have hgreat : IsGreatest ((fun f : X → ℝ ↦ stationaryVar π f / κ.dirichletEnergy π f) ''
      {f : X → ℝ | 0 < κ.dirichletEnergy π f}) (κ.spectralGap π)⁻¹ := by
    refine ⟨⟨g₀, hg₀_pos, by dsimp only; rw [hg₀_var, hg₀_eq, one_div]⟩, ?_⟩
    rintro _ ⟨f, hf_pos, rfl⟩
    rw [div_le_iff₀ hf_pos]
    calc stationaryVar π f
        = (κ.spectralGap π)⁻¹ * (κ.spectralGap π * stationaryVar π f) := by
          rw [inv_mul_cancel_left₀ hγ_pos.ne']
      _ ≤ (κ.spectralGap π)⁻¹ * κ.dirichletEnergy π f :=
          mul_le_mul_of_nonneg_left (hπ.isPoincareConstant_spectralGap f)
            (inv_nonneg.mpr hγ_pos.le)
  exact hgreat.csSup_eq

/-- Poincaré inequality in relaxation-time form:
$\mathrm{Var}_\pi(f) \le t_{\mathrm{rel}}\,\mathcal{E}_{\kappa, \pi}(f)$ on a nontrivial finite
irreducible Markov chain. -/
theorem stationaryVar_le_relaxationTime_mul_dirichletEnergy [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : X → ℝ) :
    stationaryVar π f ≤ relaxationTime κ π * κ.dirichletEnergy π f := by
  have hγ_pos := spectralGap_pos_of_isIrreducible hπ
  rw [relaxationTime_eq_inv_spectralGap hπ]
  calc stationaryVar π f
      = (κ.spectralGap π)⁻¹ * (κ.spectralGap π * stationaryVar π f) := by
        rw [inv_mul_cancel_left₀ hγ_pos.ne']
    _ ≤ (κ.spectralGap π)⁻¹ * κ.dirichletEnergy π f :=
        mul_le_mul_of_nonneg_left (hπ.isPoincareConstant_spectralGap f) (inv_nonneg.mpr hγ_pos.le)

/-- Universal lower bound $1/2 \le t_{\mathrm{rel}}$ on any nontrivial finite irreducible Markov
chain with invariant probability measure `π`. -/
theorem one_half_le_relaxationTime [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    (1 / 2 : ℝ) ≤ relaxationTime κ π := by
  rw [relaxationTime_eq_inv_spectralGap hπ, ← one_div]
  exact one_div_le_one_div_of_le (spectralGap_pos_of_isIrreducible hπ) hπ.spectralGap_le_two

/-- Strict positivity `0 < relaxationTime κ π` on any nontrivial finite irreducible Markov chain. -/
theorem relaxationTime_pos [Nontrivial X]
    {κ : Kernel X X} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    0 < relaxationTime κ π :=
  lt_of_lt_of_le (by norm_num) (one_half_le_relaxationTime hπ)

end GraphLipEnergyAndRelaxation

/-! ### 2. Bakry–Émery curvature and iterated carré du champ expansion -/

section Gamma2FormulaFintype
variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Explicit zero-pinned expansion of $2\,\Gamma_2^R(f, f)(x)$ for a finite-state Markov kernel
`R` and an observable `f : X → ℝ` satisfying `f x = 0`:
$$2\,\Gamma_2^R(f, f)(x) = \Bigl(\sum_y R(x, y) f(y)\Bigr)^2 - \sum_y R(x, y) f(y)^2
  + \frac{1}{2} \sum_{y, z} R(x, y) R(y, z) (f(z) - 2 f(y))^2.$$ -/
theorem two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero (R : Kernel X X) [IsMarkovKernel R]
    {f : X → ℝ} {x : X} (hfx : f x = 0) :
    2 * markovCarreDuChampIter R f f x =
      (∑ y : X, (R x).real {y} * f y) ^ 2 - ∑ y : X, (R x).real {y} * (f y) ^ 2 +
        (1 / 2 : ℝ) * ∑ y : X, ∑ z : X, (R x).real {y} * (R y).real {z} *
          (f z - 2 * f y) ^ 2 := by
  have hf_bm : IsBoundedMeasurable f :=
    ⟨measurable_of_countable f, supNorm f, abs_le_supNorm_of_finite f⟩
  have h4 := four_mul_markovCarreDuChampIter_self_eq_integral R hf_bm x
  have hint1 : (∫ y, (∫ z, (f z - 2 * f y + f x) ^ 2 ∂(R y)) ∂(R x)) =
      ∑ y : X, ∑ z : X, (R x).real {y} * (R y).real {z} * (f z - 2 * f y) ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hfx, add_zero, smul_eq_mul]; ring
  have hint2 : (∫ y, (f y) ^ 2 ∂(R x)) = ∑ y : X, (R x).real {y} * (f y) ^ 2 := by
    rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul]
  have hint3 : (∫ y, f y ∂(R x)) = ∑ y : X, (R x).real {y} * f y := by
    rw [integral_fintype Integrable.of_finite]; simp_rw [smul_eq_mul]
  rw [hint1, hint2, hint3] at h4; linarith

end Gamma2FormulaFintype

section Gamma2LowerFinite
variable {X : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

private lemma isBoundedMeasurable_of_finite (f : X → ℝ) : IsBoundedMeasurable f :=
  ⟨measurable_of_countable f, supNorm f, abs_le_supNorm_of_finite f⟩

/-- Universal lower bound $-\Gamma_\kappa(f, f)(x) \le \Gamma_{2, \kappa}(f, f)(x)$ for every
Markov kernel `κ` on a finite discrete state space. -/
theorem neg_markovCarreDuChamp_le_markovCarreDuChampIter (κ : Kernel X X) [IsMarkovKernel κ]
    (f : X → ℝ) (x : X) :
    -markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x := by
  cases nonempty_fintype X
  let g : X → ℝ := f - fun _ ↦ f x
  have hf_bm := isBoundedMeasurable_of_finite f
  have hc_bm : IsBoundedMeasurable (fun _ : X ↦ f x) := isBoundedMeasurable_const (f x)
  have hg_bm : IsBoundedMeasurable g := hf_bm.sub hc_bm
  have hgx : g x = 0 := sub_self (f x)
  have hΓ_eq : markovCarreDuChamp κ g g x = markovCarreDuChamp κ f f x := by
    dsimp only [g]
    rw [markovCarreDuChamp_sub_left κ hf_bm hc_bm hg_bm x,
      markovCarreDuChamp_const_left κ (f x) _ x, sub_zero,
      markovCarreDuChamp_sub_right κ hf_bm hf_bm hc_bm x,
      markovCarreDuChamp_const_right κ f (f x) x, sub_zero]
  have hΓ2_eq : markovCarreDuChampIter κ g g x = markovCarreDuChampIter κ f f x := by
    dsimp only [g]
    rw [markovCarreDuChampIter_sub_left κ hf_bm hc_bm hg_bm x,
      markovCarreDuChampIter_const_left κ (f x) _ x, sub_zero,
      markovCarreDuChampIter_sub_right κ hf_bm hf_bm hc_bm x,
      markovCarreDuChampIter_const_right κ f (f x) x, sub_zero]
  have h2Γ : 2 * markovCarreDuChamp κ g g x = ∑ y : X, (κ x).real {y} * (g y) ^ 2 := by
    rw [two_mul_markovCarreDuChamp_self_eq_integral_sq κ Integrable.of_finite Integrable.of_finite,
      integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hgx, sub_zero, smul_eq_mul]
  have h2Γ2 := two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero κ hgx
  have hsq1 : 0 ≤ (∑ y : X, (κ x).real {y} * g y) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ∑ y : X, ∑ z : X, (κ x).real {y} * (κ y).real {z} * (g z - 2 * g y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
  rw [← hΓ_eq, ← hΓ2_eq]; linarith

end Gamma2LowerFinite

section BakryEmeryDef
variable {X : Type*} [MeasurableSpace X]

/-- Bakry–Émery curvature $\mathrm{BE}(\mathcal{X}, P)$ of a transition kernel `κ`, defined as the
supremum of `c : ℝ` such that $\frac{1}{2}\mathcal{L}_\kappa \Gamma_\kappa(f, f)(x) \ge
\Gamma_\kappa(f, \mathcal{L}_\kappa f)(x) + c\,\Gamma_\kappa(f, f)(x)$ for all `f : X → ℝ` and
`x : X`. -/
def bakryEmeryCurvature (κ : Kernel X X) : ℝ :=
  sSup {c : ℝ | ∀ (f : X → ℝ) (x : X),
    (1 / 2 : ℝ) * markovDiffGenerator κ (markovCarreDuChamp κ f f) x ≥
      markovCarreDuChamp κ f (markovDiffGenerator κ f) x + c * markovCarreDuChamp κ f f x}

/-- Definitional unfolding of `bakryEmeryCurvature`. -/
lemma bakryEmeryCurvature_def (κ : Kernel X X) :
    bakryEmeryCurvature κ =
      sSup {c : ℝ | ∀ (f : X → ℝ) (x : X),
        (1 / 2 : ℝ) * markovDiffGenerator κ (markovCarreDuChamp κ f f) x ≥
          markovCarreDuChamp κ f (markovDiffGenerator κ f) x + c * markovCarreDuChamp κ f f x} := by
  rfl

/-- Reformulation of `bakryEmeryCurvature` directly in terms of `markovCarreDuChampIter`:
`sSup {c | ∀ f x, c * Γ(f, f)(x) ≤ Γ₂(f, f)(x)}`. -/
theorem bakryEmeryCurvature_eq_sSup_iter (κ : Kernel X X) :
    bakryEmeryCurvature κ =
      sSup {c : ℝ | ∀ (f : X → ℝ) (x : X),
        c * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x} := by
  rw [bakryEmeryCurvature_def]; congr 1; ext c
  refine forall_congr' fun f ↦ forall_congr' fun x ↦ ?_
  rw [markovCarreDuChampIter_self_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BakryEmeryDef

section BakryEmeryFinite
variable {X : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- For every Markov kernel on a finite discrete state space, `-1` belongs to the defining
Bakry–Émery curvature set, so the curvature set is nonempty. -/
theorem nonempty_bakryEmeryCurvature_set (κ : Kernel X X) [IsMarkovKernel κ] :
    {c : ℝ | ∀ (f : X → ℝ) (x : X),
      c * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x}.Nonempty :=
  ⟨-1, fun f x ↦ by
    simpa only [neg_one_mul] using neg_markovCarreDuChamp_le_markovCarreDuChampIter κ f x⟩

/-- On a nontrivial finite irreducible Markov chain, the defining Bakry–Émery curvature set is
bounded above. -/
theorem bddAbove_bakryEmeryCurvature_set [Nontrivial X] (κ : Kernel X X) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    BddAbove {c : ℝ | ∀ (f : X → ℝ) (x : X),
      c * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x} := by
  classical
  cases nonempty_fintype X
  obtain ⟨x₀, _⟩ := exists_pair_ne X
  obtain ⟨y₀, hy₀⟩ := exists_directedDist_eq_one_of_nontrivial κ x₀
  obtain ⟨hne₀, hpos₀⟩ := (directedDist_eq_one_iff κ x₀ y₀).mp hy₀
  let f₀ : X → ℝ := fun z ↦ if z = x₀ then 1 else 0
  have hΓ_pos : 0 < markovCarreDuChamp κ f₀ f₀ x₀ := by
    have h2 := two_mul_markovCarreDuChamp_self_eq_integral_sq κ (x := x₀) (f := f₀)
      Integrable.of_finite Integrable.of_finite
    rw [integral_fintype Integrable.of_finite] at h2
    have hsingle : (κ x₀).real {y₀} ≤ 2 * markovCarreDuChamp κ f₀ f₀ x₀ := by
      rw [h2]
      calc (κ x₀).real {y₀} = (κ x₀).real {y₀} • (f₀ y₀ - f₀ x₀) ^ 2 := by simp [f₀, hne₀.symm]
        _ ≤ ∑ y : X, (κ x₀).real {y} • (f₀ y - f₀ x₀) ^ 2 :=
            Finset.single_le_sum (f := fun y : X ↦ (κ x₀).real {y} • (f₀ y - f₀ x₀) ^ 2)
              (fun y _ ↦ smul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ y₀)
    linarith
  exact ⟨markovCarreDuChampIter κ f₀ f₀ x₀ / markovCarreDuChamp κ f₀ f₀ x₀,
    fun c hc ↦ (le_div_iff₀ hΓ_pos).mpr (hc f₀ x₀)⟩

/-- Attainment of the Bakry–Émery curvature supremum: for every Markov kernel `κ` on a finite
discrete state space, `bakryEmeryCurvature κ * Γ(f, f)(x) ≤ Γ₂(f, f)(x)` holds pointwise for all
`f` and `x`. -/
theorem bakryEmeryCurvature_mul_markovCarreDuChamp_le (κ : Kernel X X) [IsMarkovKernel κ]
    (f : X → ℝ) (x : X) :
    bakryEmeryCurvature κ * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x := by
  have hΓ_nn := markovCarreDuChamp_self_nonneg κ (x := x) (f := f)
    Integrable.of_finite Integrable.of_finite
  rcases eq_or_lt_of_le hΓ_nn with hΓ0 | hΓ_pos
  · have hneg := neg_markovCarreDuChamp_le_markovCarreDuChampIter κ f x
    rw [← hΓ0] at hneg ⊢; linarith
  · rw [bakryEmeryCurvature_eq_sSup_iter, ← le_div_iff₀ hΓ_pos]
    exact csSup_le (nonempty_bakryEmeryCurvature_set κ) fun c hc ↦
      (le_div_iff₀ hΓ_pos).mpr (hc f x)

/-- Generator form of Bakry–Émery curvature attainment:
$\frac{1}{2}\mathcal{L}_\kappa \Gamma_\kappa(f, f)(x) \ge
\Gamma_\kappa(f, \mathcal{L}_\kappa f)(x) +
\mathrm{BE}(\mathcal{X}, \kappa)\,\Gamma_\kappa(f, f)(x)$ for every finite-state Markov kernel
`κ`. -/
theorem le_half_markovDiffGenerator_markovCarreDuChamp (κ : Kernel X X) [IsMarkovKernel κ]
    (f : X → ℝ) (x : X) :
    markovCarreDuChamp κ f (markovDiffGenerator κ f) x +
      bakryEmeryCurvature κ * markovCarreDuChamp κ f f x ≤
      (1 / 2 : ℝ) * markovDiffGenerator κ (markovCarreDuChamp κ f f) x := by
  have h := bakryEmeryCurvature_mul_markovCarreDuChamp_le κ f x
  rw [markovCarreDuChampIter_self_eq] at h; linarith

/-- Characterization of non-negative Bakry–Émery curvature on any finite discrete state space
(including singleton spaces): `0 ≤ bakryEmeryCurvature κ` if and only if
`0 ≤ markovCarreDuChampIter κ f f x` for all `f : X → ℝ` and `x : X`. -/
theorem bakryEmeryCurvature_nonneg_iff (κ : Kernel X X) [IsMarkovKernel κ] :
    0 ≤ bakryEmeryCurvature κ ↔ ∀ (f : X → ℝ) (x : X), 0 ≤ markovCarreDuChampIter κ f f x := by
  constructor
  · intro hcurv f x
    have hΓ_nn := markovCarreDuChamp_self_nonneg κ (x := x) (f := f)
      Integrable.of_finite Integrable.of_finite
    exact (mul_nonneg hcurv hΓ_nn).trans (bakryEmeryCurvature_mul_markovCarreDuChamp_le κ f x)
  · intro hiter
    rw [bakryEmeryCurvature_eq_sSup_iter]
    by_cases hex : ∃ (f₀ : X → ℝ) (x₀ : X), 0 < markovCarreDuChamp κ f₀ f₀ x₀
    · obtain ⟨f₀, x₀, hpos⟩ := hex
      have hbdd : BddAbove {c : ℝ | ∀ (f : X → ℝ) (x : X),
          c * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x} :=
        ⟨markovCarreDuChampIter κ f₀ f₀ x₀ / markovCarreDuChamp κ f₀ f₀ x₀,
          fun c hc ↦ (le_div_iff₀ hpos).mpr (hc f₀ x₀)⟩
      exact le_csSup hbdd fun f x ↦ by simpa only [zero_mul] using hiter f x
    · push Not at hex
      have huniv : {c : ℝ | ∀ (f : X → ℝ) (x : X),
          c * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x} = Set.univ := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro f x
        have h0 := le_antisymm (hex f x)
          (markovCarreDuChamp_self_nonneg κ Integrable.of_finite Integrable.of_finite)
        rw [h0, mul_zero]; exact hiter f x
      rw [huniv, Real.sSup_univ]

/-- Non-negative iterated carré du champ implies `0 ≤ bakryEmeryCurvature κ` on any finite
discrete state space without requiring nontriviality or irreducibility. -/
theorem bakryEmeryCurvature_nonneg_of_iter_nonneg (κ : Kernel X X) [IsMarkovKernel κ]
    (h : ∀ (f : X → ℝ) (x : X), 0 ≤ markovCarreDuChampIter κ f f x) :
    0 ≤ bakryEmeryCurvature κ :=
  (bakryEmeryCurvature_nonneg_iff κ).mpr h

end BakryEmeryFinite

/-! ### 3. Continuous-time and discrete-time mixing-time cutoff predicates -/

section CutoffPredicates

/-- Continuous-time mixing-time ratio cutoff: for every precision $\varepsilon \in (0, 1)$,
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{mix}}^{(n)}(1 - \varepsilon) \to 1$ as
$n \to \infty$. -/
def HasMixingCutoff (t_mix : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε)) atTop (𝓝 1)

/-- Definitional unfolding of `HasMixingCutoff`. -/
lemma hasMixingCutoff_def (t_mix : ℕ → ℝ → ℝ) :
    HasMixingCutoff t_mix =
      ∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε)) atTop (𝓝 1) := by rfl

@[simp, grind =]
lemma hasMixingCutoff_iff (t_mix : ℕ → ℝ → ℝ) :
    HasMixingCutoff t_mix ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε)) atTop (𝓝 1) := by
  rfl

/-- Symmetry reduction for `HasMixingCutoff`: if $t_{\mathrm{mix}}^{(n)}(1/2) \ne 0$ eventually and
$t_{\mathrm{mix}}^{(n)}(\varepsilon) / t_{\mathrm{mix}}^{(n)}(1 - \varepsilon) \to 1$ holds for
every $\varepsilon \in (0, 1/2)$, then `HasMixingCutoff t_mix` holds for all
$\varepsilon \in (0, 1)$. -/
theorem hasMixingCutoff_of_lt_half {t_mix : ℕ → ℝ → ℝ}
    (hhalf : ∀ᶠ n in atTop, t_mix n (1 / 2) ≠ 0)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto (fun n ↦ t_mix n ε / t_mix n (1 - ε)) atTop (𝓝 1)) :
    HasMixingCutoff t_mix := by
  intro ε hε₀ hε₁
  rcases lt_trichotomy ε (1 / 2 : ℝ) with hlt | rfl | hgt
  · exact h ε hε₀ hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hhalf] with n hn
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hn]
  · have h1 := (h (1 - ε) (by linarith) (by linarith)).inv₀ one_ne_zero
    rw [inv_one] at h1
    exact h1.congr fun n ↦ by rw [sub_sub_cancel, inv_div]

/-- Discrete-time mixing-time ratio cutoff: for every precision $\varepsilon \in (0, 1)$,
$(t_{\mathrm{mix}, d}^{(n)}(\varepsilon) : \mathbb{R}) /
(t_{\mathrm{mix}, d}^{(n)}(1 - \varepsilon) : \mathbb{R}) \to 1$ as $n \to \infty$. -/
def HasDiscreteMixingCutoff (t_mix_d : ℕ → ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n ↦ (t_mix_d n ε : ℝ) / (t_mix_d n (1 - ε) : ℝ)) atTop (𝓝 1)

/-- Definitional unfolding of `HasDiscreteMixingCutoff`. -/
lemma hasDiscreteMixingCutoff_def (t_mix_d : ℕ → ℝ → ℕ) :
    HasDiscreteMixingCutoff t_mix_d =
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n ↦ (t_mix_d n ε : ℝ) / (t_mix_d n (1 - ε) : ℝ)) atTop (𝓝 1) := by rfl

@[simp, grind =]
lemma hasDiscreteMixingCutoff_iff (t_mix_d : ℕ → ℝ → ℕ) :
    HasDiscreteMixingCutoff t_mix_d ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n ↦ (t_mix_d n ε : ℝ) / (t_mix_d n (1 - ε) : ℝ)) atTop (𝓝 1) := by rfl

/-- Bridge between `HasDiscreteMixingCutoff` and `HasMixingCutoff` of the real-cast mixing time. -/
theorem hasDiscreteMixingCutoff_iff_hasMixingCutoff (t_mix_d : ℕ → ℝ → ℕ) :
    HasDiscreteMixingCutoff t_mix_d ↔ HasMixingCutoff (fun n ε ↦ (t_mix_d n ε : ℝ)) := by rfl

end CutoffPredicates

end Papers.arxiv_2609_28518

end
