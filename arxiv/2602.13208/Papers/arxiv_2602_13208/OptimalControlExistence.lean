module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.OptimalControl
public import Papers.arxiv_2602_13208.VolterraCounterexamples
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Repaired Optimal Control Existence and Lukes–Fleming Applicability Counterexample

Formalizes the repaired optimal-control existence claim of Section 6
(`Monkeypox-Spread-Control-preprint.tex`, lines 170 and 1474–1477, citing `\cite{Lukes,Fleming}`)
under standard Lean axioms:

1. **Compactness of Lipschitz-bounded admissible controls**: defines `lipschitzAdmissibleControls`
   and the continuous-map compact set `lipschitzControlCompactSet`, and proves compactness
   `isCompact_lipschitzControlCompactSet` via Tychonoff product compactness and Arzelà–Ascoli
   (`ArzelaAscoli.isCompact_of_equicontinuous`).
2. **Repaired existence of optimal controls**: under the coupled AB-Volterra closed-ball contraction
   and self-map hypotheses (from `ExistenceUniqueness.lean`) on a compact control subset $K$
   (including `lipschitzControlCompactSet`), proves continuous dependence $u \mapsto X_u$ and
   $u \mapsto J(X_u, u)$, and deduces existence of an optimal control pair
   `exists_optimal_control_of_compact_controls`, instantiated jointly on `section7Rates`.
3. **Lukes–Fleming applicability counterexample**: proves
   `lukes_fleming_nonuniqueness_cost_counterexample` showing that Lipschitz drift plus uncoupled
   diagonal contraction (failing the coupled AB contraction $\frac{1-\alpha}{B} L_{\mathrm{coupled}}
   < 1$) does not yield unique state trajectories or well-defined objective values $u \mapsto J(u)$.

## Main declarations

- `Papers.«arxiv-2602.13208».lipschitzAdmissibleControls`,
  `Papers.«arxiv-2602.13208».lipschitzControlCompactSet`,
  `Papers.«arxiv-2602.13208».isCompact_lipschitzControlCompactSet`:
  compactness of equicontinuous $L_u$-Lipschitz box controls on $[0, t_f]$.
- `Papers.«arxiv-2602.13208».exists_optimal_control_of_compact_controls`,
  `Papers.«arxiv-2602.13208».exists_optimal_control_section7_lipschitz`:
  repaired optimal-control existence theorem and joint non-vacuous benchmark witness.
- `Papers.«arxiv-2602.13208».lukes_fleming_nonuniqueness_cost_counterexample`:
  positive-rate counterexample refuting direct application of `\cite{Lukes,Fleming}` without
  coupled AB contraction.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Introduction (line 170)
  and Section 6 (`\label{sec:6}`, lines 1474–1477).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set Topology
open scoped Topology NNReal

private lemma fin8_forall_opt {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### Part 1: Compactness of Bounded Lipschitz Admissible Controls via Arzelà–Ascoli -/

/-- Set of $L_u$-Lipschitz admissible controls $u : [0, t_f] \to [0, 9/10]^3$. -/
def lipschitzAdmissibleControls (tf Lu : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u ∈ admissibleControls tf |
    ∀ s ∈ Icc (0 : ℝ) tf, ∀ t ∈ Icc (0 : ℝ) tf, ∀ k : Fin 3, |u s k - u t k| ≤ Lu * |s - t|}

/-- Membership characterization for `lipschitzAdmissibleControls`. -/
@[simp] theorem mem_lipschitzAdmissibleControls_iff {tf Lu : ℝ} {u : ℝ → Fin 3 → ℝ} :
    u ∈ lipschitzAdmissibleControls tf Lu ↔
      u ∈ admissibleControls tf ∧
        ∀ s ∈ Icc (0 : ℝ) tf, ∀ t ∈ Icc (0 : ℝ) tf, ∀ k : Fin 3,
          |u s k - u t k| ≤ Lu * |s - t| := by
  rfl

/-- Canonical continuous-map compact control set $C([0, t_f], \mathrm{Fin}\,3 \to \mathbb{R})$ of
$L_u$-Lipschitz controls taking values in `controlBox`. -/
def lipschitzControlCompactSet (tf Lu : ℝ) : Set C(Icc (0 : ℝ) tf, Fin 3 → ℝ) :=
  {u | (∀ t : Icc (0 : ℝ) tf, u t ∈ controlBox) ∧
    ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |u s k - u t k| ≤ Lu * |s.1 - t.1|}

/-- Membership characterization for `lipschitzControlCompactSet`. -/
@[simp] theorem mem_lipschitzControlCompactSet_iff {tf Lu : ℝ}
    {u : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)} :
    u ∈ lipschitzControlCompactSet tf Lu ↔
      (∀ t : Icc (0 : ℝ) tf, u t ∈ controlBox) ∧
        ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |u s k - u t k| ≤ Lu * |s.1 - t.1| := by
  rfl

/-- Clamped extension of a continuous control `u : C(Icc 0 tf, Fin 3 → ℝ)` to `ℝ → Fin 3 → ℝ`. -/
noncomputable def extendControl (tf : ℝ) (u : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)) :
    ℝ → Fin 3 → ℝ := by
  classical
  exact fun t ↦ if ht : t ∈ Icc (0 : ℝ) tf then u ⟨t, ht⟩ else 0

/-- Evaluation of `extendControl` on `[0, tf]`. -/
@[simp] theorem extendControl_apply_mem {tf : ℝ} (u : C(Icc (0 : ℝ) tf, Fin 3 → ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) tf) : extendControl tf u t = u ⟨t, ht⟩ := by
  classical
  dsimp only [extendControl]; simp [ht]

/-- Continuity of `extendControl tf u` on `[0, tf]`. -/
theorem continuousOn_extendControl {tf : ℝ} (u : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)) :
    ContinuousOn (extendControl tf u) (Icc (0 : ℝ) tf) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc (0 : ℝ) tf).domRestrict (extendControl tf u) = u := by
    ext ⟨t, ht⟩ k; dsimp only [Set.domRestrict_apply]; rw [extendControl_apply_mem u ht]
  rw [heq]; exact u.continuous

/-- Every element of `lipschitzControlCompactSet tf Lu` extends to a member of
`lipschitzAdmissibleControls tf Lu`. -/
theorem extendControl_mem_lipschitzAdmissibleControls {tf Lu : ℝ}
    {u : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)} (hu : u ∈ lipschitzControlCompactSet tf Lu) :
    extendControl tf u ∈ lipschitzAdmissibleControls tf Lu := by
  refine ⟨mem_admissibleControls_iff.mpr fun t ht ↦ ?_, fun s hs t ht k ↦ ?_⟩
  · rw [extendControl_apply_mem u ht]
    exact mem_controlBox_iff.mp (hu.1 ⟨t, ht⟩)
  · rw [extendControl_apply_mem u hs, extendControl_apply_mem u ht]
    exact hu.2 ⟨s, hs⟩ ⟨t, ht⟩ k

/-- Every element of `lipschitzAdmissibleControls tf Lu` with `0 ≤ Lu` is continuous on
`[0, tf]`. -/
theorem lipschitzControl_continuousOn {tf Lu : ℝ} {u : ℝ → Fin 3 → ℝ} (_ : 0 ≤ Lu)
    (hu : u ∈ lipschitzAdmissibleControls tf Lu) :
    ContinuousOn u (Icc (0 : ℝ) tf) := by
  rw [continuousOn_pi]
  intro k
  have hlip : LipschitzOnWith (Real.toNNReal Lu) (fun t ↦ u t k) (Icc 0 tf) := by
    refine LipschitzOnWith.of_dist_le' fun s hs t ht ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact hu.2 s hs t ht k
  exact hlip.continuousOn

/-- The identically zero continuous map lies in `lipschitzControlCompactSet tf Lu` for `0 ≤ Lu`. -/
theorem zero_mem_lipschitzControlCompactSet {tf Lu : ℝ} (hLu : 0 ≤ Lu) :
    (0 : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)) ∈ lipschitzControlCompactSet tf Lu := by
  refine ⟨fun _ ↦ mem_controlBox_iff.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩, fun s t k ↦ ?_⟩
  simp only [ContinuousMap.coe_zero, Pi.zero_apply, sub_zero, abs_zero]
  exact mul_nonneg hLu (abs_nonneg _)

/-- **Arzelà–Ascoli compactness theorem for admissible controls**: for any `Lu ≥ 0` and any
closed interval `[0, tf]`, `lipschitzControlCompactSet tf Lu` is compact in the uniform/compact-open
topology on `C(Icc 0 tf, Fin 3 → ℝ)`. -/
theorem isCompact_lipschitzControlCompactSet (tf Lu : ℝ) (hLu : 0 ≤ Lu) :
    IsCompact (lipschitzControlCompactSet tf Lu) := by
  let S := lipschitzControlCompactSet tf Lu
  have hS_lip : ∀ u : S, LipschitzWith (Real.toNNReal Lu) (fun t : Icc (0 : ℝ) tf ↦ u.1 t) := by
    intro u
    refine LipschitzWith.of_dist_le' fun s t ↦ ?_
    rw [dist_pi_le_iff (mul_nonneg hLu dist_nonneg)]
    intro k
    simpa only [Real.dist_eq, Subtype.dist_eq] using u.2.2 s t k
  have hS_eqcont : Equicontinuous ((↑) : S → Icc (0 : ℝ) tf → Fin 3 → ℝ) :=
    (LipschitzWith.uniformEquicontinuous (fun u : S ↦ (u.1 : Icc (0 : ℝ) tf → Fin 3 → ℝ))
      (Real.toNNReal Lu) hS_lip).equicontinuous
  let Pbox : Icc (0 : ℝ) tf → Set (Fin 3 → ℝ) := fun _ ↦ controlBox
  have hbox_eq : controlBox = Set.pi Set.univ (fun _ : Fin 3 ↦ Icc (0 : ℝ) (9 / 10)) := by
    ext v; simp only [mem_controlBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hPbox_compact : IsCompact (Set.pi Set.univ Pbox) := by
    refine isCompact_univ_pi fun _ ↦ ?_
    dsimp only [Pbox]; rw [hbox_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hClosed_pt : IsClosed {f : Icc (0 : ℝ) tf → Fin 3 → ℝ |
      (∀ t, f t ∈ controlBox) ∧
      ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |f s k - f t k| ≤ Lu * |s.1 - t.1|} := by
    have h1 : IsClosed {f : Icc (0 : ℝ) tf → Fin 3 → ℝ | ∀ t, f t ∈ controlBox} := by
      have heq : {f : Icc (0 : ℝ) tf → Fin 3 → ℝ | ∀ t, f t ∈ controlBox} =
          Set.pi Set.univ Pbox := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Pbox]
      rw [heq]
      refine isClosed_set_pi fun _ _ ↦ ?_
      dsimp only [Pbox]; rw [hbox_eq]
      exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have h2 : IsClosed {f : Icc (0 : ℝ) tf → Fin 3 → ℝ |
        ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |f s k - f t k| ≤ Lu * |s.1 - t.1|} := by
      have heq : {f : Icc (0 : ℝ) tf → Fin 3 → ℝ |
          ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |f s k - f t k| ≤ Lu * |s.1 - t.1|} =
          ⋂ (s : Icc (0 : ℝ) tf), ⋂ (t : Icc (0 : ℝ) tf), ⋂ (k : Fin 3),
            {f : Icc (0 : ℝ) tf → Fin 3 → ℝ | |f s k - f t k| ≤ Lu * |s.1 - t.1|} := by
        ext f; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      rw [heq]
      refine isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ isClosed_iInter fun k ↦ ?_
      have hsub : Continuous (fun f : Icc (0 : ℝ) tf → Fin 3 → ℝ ↦ f s k - f t k) :=
        Continuous.sub ((continuous_apply k).comp (continuous_apply s))
          ((continuous_apply k).comp (continuous_apply t))
      exact isClosed_le hsub.abs continuous_const
    exact h1.inter h2
  have hEq_pt : ContinuousMap.toFun '' S =
      {f : Icc (0 : ℝ) tf → Fin 3 → ℝ |
        (∀ t, f t ∈ controlBox) ∧
        ∀ s t : Icc (0 : ℝ) tf, ∀ k : Fin 3, |f s k - f t k| ≤ Lu * |s.1 - t.1|} := by
    refine subset_antisymm (by rintro f ⟨u, hu, rfl⟩; exact hu) ?_
    rintro f ⟨hf_box, hf_lip⟩
    have hf_cont : Continuous f := by
      rw [continuous_pi_iff]
      intro k
      refine LipschitzWith.continuous (K := Real.toNNReal Lu) ?_
      refine LipschitzWith.of_dist_le' fun s t ↦ ?_
      rw [Real.dist_eq, Subtype.dist_eq]
      exact hf_lip s t k
    exact ⟨⟨f, hf_cont⟩, ⟨hf_box, hf_lip⟩, rfl⟩
  have hCompact_pt : IsCompact (ContinuousMap.toFun '' S) := by
    rw [hEq_pt]
    refine hPbox_compact.of_isClosed_subset hClosed_pt fun f hf ↦ ?_
    intro t _; exact hf.1 t
  exact ArzelaAscoli.isCompact_of_equicontinuous S hCompact_pt hS_eqcont

/-! ### Part 2: Continuous State-and-Cost Dependence and Optimal Control Existence -/

private lemma abs_abIntegral_le_opt {α B T t M : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (ht : t ∈ Icc (0 : ℝ) T) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ M) :
    |MeasureTheory.abIntegral α B 0 g t| ≤
      ((1 - α) / B + T ^ α / (B * Real.Gamma α)) * M := by
  have h1 := MeasureTheory.norm_abIntegral_le (a := 0) hα0 hα1 hB ht.1 fun s hs ↦
    (Real.norm_eq_abs (g s)).trans_le (hM s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [Real.norm_eq_abs, sub_zero] at h1
  have hBG : 0 < B * Real.Gamma α := mul_pos hB (Real.Gamma_pos_of_pos hα0)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hBG.le))
    hM0)

private noncomputable def controlDriftMatrix (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) (i j : Fin 8) : ℝ :=
  let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
  let Rm := p.β3 ^ α * m 7 / NrMin
  match i with
  | 0 => match j with
    | 0 => Hm + p.μh ^ α + uMax 0 | 1 => Hm | 2 => Hm + p.β2 ^ α | 3 => Hm + p.φ ^ α
    | 4 => Hm | 5 => 0 | 6 => 0 | 7 => p.β1 ^ α
  | 1 => match j with
    | 0 => Hm | 1 => Hm + (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) | 2 => Hm + p.β2 ^ α | 3 => Hm
    | 4 => Hm | 5 => 0 | 6 => 0 | 7 => p.β1 ^ α
  | 2 => match j with
    | 0 => 0 | 1 => p.α1 ^ α | 2 => p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 3 => match j with
    | 0 => 0 | 1 => p.α2 ^ α | 2 => uMax 2 | 3 => p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 4 => match j with
    | 0 => uMax 0 | 1 => 0 | 2 => p.γ ^ α + uMax 1 | 3 => p.τ ^ α
    | 4 => p.μh ^ α | 5 => 0 | 6 => 0 | 7 => 0
  | 5 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => Rm + p.μr ^ α | 6 => Rm | 7 => Rm + p.β3 ^ α
  | 6 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => Rm | 6 => Rm + (p.μr ^ α + p.α3 ^ α) | 7 => Rm + p.β3 ^ α
  | 7 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => p.α3 ^ α | 7 => p.μr ^ α + p.δr ^ α

private lemma sum_controlDriftMatrix_eq (p : MonkeypoxRates) (α : ℝ)
    (m : Fin 8 → ℝ) (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) (j : Fin 8) :
    ∑ i : Fin 8, controlDriftMatrix p α m NhMin NrMin uMax i j =
      coupledLipschitzConst p α m NhMin NrMin uMax j := by
  rw [Fin.sum_univ_eight]; revert j; refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [controlDriftMatrix]; rw [coupledLipschitzConst_def]; ring)

private lemma controlDriftMatrix_nonneg {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu : ∀ k, 0 ≤ uMax k) (i j : Fin 8) :
    0 ≤ controlDriftMatrix p α m NhMin NrMin uMax i j := by
  rcases MonkeypoxRates.isNonneg_iff.mp hp with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hm2 := hm 2; have hm7 := hm 7; have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  revert i j; refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [controlDriftMatrix] <;> positivity

private lemma abs_frac_sub_le_opt {Bx By Bmax sx sy Ax Ay Nmin : ℝ}
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay)
    (hBy0 : 0 ≤ By) (hByM : By ≤ Bmax) (hNmin : 0 < Nmin)
    (hdx : Nmin ≤ sx + Ax) (hdy : Nmin ≤ sy + Ay) :
    |Bx * sx / (sx + Ax) - By * sy / (sy + Ay)| ≤
      |Bx - By| + (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
  have hdx0 : 0 < sx + Ax := hNmin.trans_le hdx
  have hdy0 : 0 < sy + Ay := hNmin.trans_le hdy
  have hsplit : Bx * sx / (sx + Ax) - By * sy / (sy + Ay) =
      (Bx - By) * (sx / (sx + Ax)) +
        By * ((sx - sy) * Ay - sy * (Ax - Ay)) / ((sx + Ax) * (sy + Ay)) := by
    field_simp [hdx0.ne', hdy0.ne']; ring
  have ht1 : |(Bx - By) * (sx / (sx + Ax))| ≤ |Bx - By| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hsx hdx0.le)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one hdx0).mpr (le_add_of_nonneg_right hAx))
  have ht2 : |By * ((sx - sy) * Ay - sy * (Ax - Ay)) / ((sx + Ax) * (sy + Ay))| ≤
      (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
    rw [abs_div, abs_mul, abs_of_nonneg hBy0, abs_of_pos (mul_pos hdx0 hdy0)]
    have hnum : |(sx - sy) * Ay - sy * (Ax - Ay)| ≤
        (sy + Ay) * (|sx - sy| + |Ax - Ay|) := by
      have ha := abs_sub ((sx - sy) * Ay) (sy * (Ax - Ay))
      rw [abs_mul, abs_mul, abs_of_nonneg hAy, abs_of_nonneg hsy] at ha
      nlinarith [abs_nonneg (sx - sy), abs_nonneg (Ax - Ay)]
    have h1 : By * |(sx - sy) * Ay - sy * (Ax - Ay)| / ((sx + Ax) * (sy + Ay)) ≤
        By * ((sy + Ay) * (|sx - sy| + |Ax - Ay|)) / ((sx + Ax) * (sy + Ay)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hBy0) (mul_pos hdx0 hdy0).le
    have h2 : By * ((sy + Ay) * (|sx - sy| + |Ax - Ay|)) / ((sx + Ax) * (sy + Ay)) =
        (By / (sx + Ax)) * (|sx - sy| + |Ax - Ay|) := by
      field_simp [hdx0.ne', hdy0.ne']
    have h3 : By / (sx + Ax) ≤ Bmax / Nmin :=
      div_le_div₀ (hBy0.trans hByM) hByM hNmin hdx
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
  exact hsplit ▸ (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma trajectory_diff_le_of_solutions {p : MonkeypoxRates} {α B tf Lmax : ℝ}
    {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {u v : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)} {X Y : TrajectorySpace tf}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (htf : 0 ≤ tf)
    (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu_box : ∀ t : Icc (0 : ℝ) tf, u t ∈ controlBox)
    (huMax : ∀ k : Fin 3, 9 / 10 ≤ uMax k)
    (hX_cyl : ∀ t ∈ Icc (0 : ℝ) tf, TrajectorySpace.toStatePath tf X t ∈ CylinderSet m NhMin NrMin)
    (hY_cyl : ∀ t ∈ Icc (0 : ℝ) tf, TrajectorySpace.toStatePath tf Y t ∈ CylinderSet m NhMin NrMin)
    (hX_sol : IsControlledABVolterraSolution p α B tf (extendControl tf u) x₀
      (TrajectorySpace.toStatePath tf X))
    (hY_sol : IsControlledABVolterraSolution p α B tf (extendControl tf v) x₀
      (TrajectorySpace.toStatePath tf Y))
    (hLmax : ∀ j : Fin 8, coupledLipschitzConst p α m NhMin NrMin uMax j ≤ Lmax)
    (hcontr : ((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * Lmax < 1) :
    ‖X - Y‖ ≤ (((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * (2 * m 0 + 4 * m 2) /
      (1 - ((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * Lmax)) * ‖u - v‖ := by
  let x := TrajectorySpace.toStatePath tf X
  let y := TrajectorySpace.toStatePath tf Y
  have hX_mem : ∀ t ∈ Icc (0 : ℝ) tf,
      x t ∈ nonnegRegion ∧ NhMin ≤ totalHuman (x t) ∧ NrMin ≤ totalRodent (x t) ∧
        ∀ i : Fin 8, x t i ≤ m i := fun t ht ↦ mem_cylinderSet_iff.mp (hX_cyl t ht)
  have hY_mem : ∀ t ∈ Icc (0 : ℝ) tf,
      y t ∈ nonnegRegion ∧ NhMin ≤ totalHuman (y t) ∧ NrMin ≤ totalRodent (y t) ∧
        ∀ i : Fin 8, y t i ≤ m i := fun t ht ↦ mem_cylinderSet_iff.mp (hY_cyl t ht)
  have hu_bdd : ∀ t ∈ Icc (0 : ℝ) tf, ∀ k : Fin 3,
      0 ≤ extendControl tf u t k ∧ extendControl tf u t k ≤ uMax k := fun t ht k ↦ by
    rw [extendControl_apply_mem u ht]
    have hk := mem_controlBox_iff.mp (hu_box ⟨t, ht⟩) k
    exact ⟨hk.1, hk.2.trans (huMax k)⟩
  have hux_cont : ContinuousOn (fun s ↦ controlledDrift p α (extendControl tf u s) (x s))
      (Icc 0 tf) :=
    continuousOn_controlledDrift_comp (continuousOn_extendControl u)
      (TrajectorySpace.continuousOn_toStatePath tf X)
      (fun s hs ↦ (hNh.trans_le (hX_mem s hs).2.1).ne')
      (fun s hs ↦ (hNr.trans_le (hX_mem s hs).2.2.1).ne')
  have hvy_cont : ContinuousOn (fun s ↦ controlledDrift p α (extendControl tf v s) (y s))
      (Icc 0 tf) :=
    continuousOn_controlledDrift_comp (continuousOn_extendControl v)
      (TrajectorySpace.continuousOn_toStatePath tf Y)
      (fun s hs ↦ (hNh.trans_le (hY_mem s hs).2.1).ne')
      (fun s hs ↦ (hNr.trans_le (hY_mem s hs).2.2.1).ne')
  let K := (1 - α) / B + tf ^ α / (B * Real.Gamma α)
  let q := K * Lmax
  have hK_nn : 0 ≤ K := add_nonneg (div_nonneg (sub_nonneg.mpr hα1) hB.le)
    (div_nonneg (Real.rpow_nonneg htf α) (mul_pos hB (Real.Gamma_pos_of_pos hα0)).le)
  have hm_nn : ∀ j : Fin 8, 0 ≤ m j := fun j ↦
    (mem_nonnegRegion_iff_forall.mp (hY_mem 0 ⟨le_rfl, htf⟩).1 j).trans
      ((hY_mem 0 ⟨le_rfl, htf⟩).2.2.2 j)
  have hm0_nn : 0 ≤ m 0 := hm_nn 0
  have hm2_nn : 0 ≤ m 2 := hm_nn 2
  have huMax_nn : ∀ k : Fin 3, 0 ≤ uMax k := fun k ↦
    (by norm_num : (0 : ℝ) ≤ 9 / 10).trans (huMax k)
  let cCtrl : Fin 8 → ℝ := fun i ↦
    if i = 0 then m 0 * ‖u - v‖
    else if i = 2 then 2 * m 2 * ‖u - v‖
    else if i = 3 then m 2 * ‖u - v‖
    else if i = 4 then (m 0 + m 2) * ‖u - v‖
    else 0
  have hcCtrl_nn : ∀ i : Fin 8, 0 ≤ cCtrl i := fun i ↦ by
    dsimp only [cCtrl]; split_ifs <;> positivity
  have hcCtrl_sum : ∑ i : Fin 8, cCtrl i = (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
    rw [Fin.sum_univ_eight]; dsimp only [cCtrl]; norm_num; ring
  have hctrl_coord : ∀ s ∈ Icc (0 : ℝ) tf, ∀ i : Fin 8,
      |controlledDrift p α (extendControl tf u s) (y s) i -
        controlledDrift p α (extendControl tf v s) (y s) i| ≤ cCtrl i := fun s hs ↦ by
    have hdu0 : |extendControl tf u s 0 - extendControl tf v s 0| ≤ ‖u - v‖ := by
      rw [extendControl_apply_mem u hs, extendControl_apply_mem v hs]
      have h1 : |u ⟨s, hs⟩ 0 - v ⟨s, hs⟩ 0| ≤ ‖u ⟨s, hs⟩ - v ⟨s, hs⟩‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u ⟨s, hs⟩ - v ⟨s, hs⟩) 0
      exact h1.trans (ContinuousMap.norm_coe_le_norm (u - v) ⟨s, hs⟩)
    have hdu1 : |extendControl tf u s 1 - extendControl tf v s 1| ≤ ‖u - v‖ := by
      rw [extendControl_apply_mem u hs, extendControl_apply_mem v hs]
      have h1 : |u ⟨s, hs⟩ 1 - v ⟨s, hs⟩ 1| ≤ ‖u ⟨s, hs⟩ - v ⟨s, hs⟩‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u ⟨s, hs⟩ - v ⟨s, hs⟩) 1
      exact h1.trans (ContinuousMap.norm_coe_le_norm (u - v) ⟨s, hs⟩)
    have hdu2 : |extendControl tf u s 2 - extendControl tf v s 2| ≤ ‖u - v‖ := by
      rw [extendControl_apply_mem u hs, extendControl_apply_mem v hs]
      have h1 : |u ⟨s, hs⟩ 2 - v ⟨s, hs⟩ 2| ≤ ‖u ⟨s, hs⟩ - v ⟨s, hs⟩‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u ⟨s, hs⟩ - v ⟨s, hs⟩) 2
      exact h1.trans (ContinuousMap.norm_coe_le_norm (u - v) ⟨s, hs⟩)
    have hshy : 0 ≤ sh (y s) := (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
      (hY_mem s hs).1).1).1
    have hshy_le : sh (y s) ≤ m 0 := by rw [sh_apply]; exact (hY_mem s hs).2.2.2 0
    have hihy : 0 ≤ ih (y s) := (mem_humanNonnegRegion_iff.mp (mem_nonnegRegion_iff.mp
      (hY_mem s hs).1).1).2.2.1
    have hihy_le : ih (y s) ≤ m 2 := by rw [ih_apply]; exact (hY_mem s hs).2.2.2 2
    refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change |controlledDrift p α (extendControl tf u s) (y s) 0 -
          controlledDrift p α (extendControl tf v s) (y s) 0| ≤ m 0 * ‖u - v‖
      rw [← sh_apply, ← sh_apply, sh_controlledDrift, sh_controlledDrift]
      have hrew : (p.θh ^ α - (p.β1 ^ α * ir (y s) + p.β2 ^ α * ih (y s)) * sh (y s) /
            totalHuman (y s) - p.μh ^ α * sh (y s) + p.φ ^ α * qh (y s) -
            extendControl tf u s 0 * sh (y s)) -
          (p.θh ^ α - (p.β1 ^ α * ir (y s) + p.β2 ^ α * ih (y s)) * sh (y s) /
            totalHuman (y s) - p.μh ^ α * sh (y s) + p.φ ^ α * qh (y s) -
            extendControl tf v s 0 * sh (y s)) =
          -(extendControl tf u s 0 - extendControl tf v s 0) * sh (y s) := by ring
      rw [hrew, abs_mul, abs_neg, abs_of_nonneg hshy, mul_comm (m 0)]
      exact mul_le_mul hdu0 hshy_le hshy (norm_nonneg _)
    · change |controlledDrift p α (extendControl tf u s) (y s) 1 -
          controlledDrift p α (extendControl tf v s) (y s) 1| ≤ 0
      rw [← eh_apply, ← eh_apply, eh_controlledDrift, eh_controlledDrift, sub_self, abs_zero]
    · change |controlledDrift p α (extendControl tf u s) (y s) 2 -
          controlledDrift p α (extendControl tf v s) (y s) 2| ≤ 2 * m 2 * ‖u - v‖
      rw [← ih_apply, ← ih_apply, ih_controlledDrift, ih_controlledDrift]
      have hrew : (p.α1 ^ α * eh (y s) - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih (y s) -
            extendControl tf u s 1 * ih (y s) - extendControl tf u s 2 * ih (y s)) -
          (p.α1 ^ α * eh (y s) - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * ih (y s) -
            extendControl tf v s 1 * ih (y s) - extendControl tf v s 2 * ih (y s)) =
          -(extendControl tf u s 1 - extendControl tf v s 1) * ih (y s) -
            (extendControl tf u s 2 - extendControl tf v s 2) * ih (y s) := by ring
      rw [hrew]
      calc |-(extendControl tf u s 1 - extendControl tf v s 1) * ih (y s) -
            (extendControl tf u s 2 - extendControl tf v s 2) * ih (y s)|
          ≤ |-(extendControl tf u s 1 - extendControl tf v s 1) * ih (y s)| +
            |(extendControl tf u s 2 - extendControl tf v s 2) * ih (y s)| := abs_sub _ _
        _ = |extendControl tf u s 1 - extendControl tf v s 1| * ih (y s) +
            |extendControl tf u s 2 - extendControl tf v s 2| * ih (y s) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hihy]
        _ ≤ ‖u - v‖ * m 2 + ‖u - v‖ * m 2 :=
            add_le_add (mul_le_mul hdu1 hihy_le hihy (norm_nonneg _))
              (mul_le_mul hdu2 hihy_le hihy (norm_nonneg _))
        _ = 2 * m 2 * ‖u - v‖ := by ring
    · change |controlledDrift p α (extendControl tf u s) (y s) 3 -
          controlledDrift p α (extendControl tf v s) (y s) 3| ≤ m 2 * ‖u - v‖
      rw [← qh_apply, ← qh_apply, qh_controlledDrift, qh_controlledDrift]
      have hrew : (p.α2 ^ α * eh (y s) - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh (y s) +
            extendControl tf u s 2 * ih (y s)) -
          (p.α2 ^ α * eh (y s) - (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * qh (y s) +
            extendControl tf v s 2 * ih (y s)) =
          (extendControl tf u s 2 - extendControl tf v s 2) * ih (y s) := by ring
      rw [hrew, abs_mul, abs_of_nonneg hihy, mul_comm (m 2)]
      exact mul_le_mul hdu2 hihy_le hihy (norm_nonneg _)
    · change |controlledDrift p α (extendControl tf u s) (y s) 4 -
          controlledDrift p α (extendControl tf v s) (y s) 4| ≤ (m 0 + m 2) * ‖u - v‖
      rw [← rh_apply, ← rh_apply, rh_controlledDrift, rh_controlledDrift]
      have hrew : (p.γ ^ α * ih (y s) + p.τ ^ α * qh (y s) - p.μh ^ α * rh (y s) +
            extendControl tf u s 0 * sh (y s) + extendControl tf u s 1 * ih (y s)) -
          (p.γ ^ α * ih (y s) + p.τ ^ α * qh (y s) - p.μh ^ α * rh (y s) +
            extendControl tf v s 0 * sh (y s) + extendControl tf v s 1 * ih (y s)) =
          (extendControl tf u s 0 - extendControl tf v s 0) * sh (y s) +
            (extendControl tf u s 1 - extendControl tf v s 1) * ih (y s) := by ring
      rw [hrew]
      calc |(extendControl tf u s 0 - extendControl tf v s 0) * sh (y s) +
            (extendControl tf u s 1 - extendControl tf v s 1) * ih (y s)|
          ≤ |(extendControl tf u s 0 - extendControl tf v s 0) * sh (y s)| +
            |(extendControl tf u s 1 - extendControl tf v s 1) * ih (y s)| := abs_add_le _ _
        _ = |extendControl tf u s 0 - extendControl tf v s 0| * sh (y s) +
            |extendControl tf u s 1 - extendControl tf v s 1| * ih (y s) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hshy, abs_of_nonneg hihy]
        _ ≤ ‖u - v‖ * m 0 + ‖u - v‖ * m 2 :=
            add_le_add (mul_le_mul hdu0 hshy_le hshy (norm_nonneg _))
              (mul_le_mul hdu1 hihy_le hihy (norm_nonneg _))
        _ = (m 0 + m 2) * ‖u - v‖ := by ring
    · change |controlledDrift p α (extendControl tf u s) (y s) 5 -
          controlledDrift p α (extendControl tf v s) (y s) 5| ≤ 0
      rw [← sr_apply, ← sr_apply, sr_controlledDrift, sr_controlledDrift, sub_self, abs_zero]
    · change |controlledDrift p α (extendControl tf u s) (y s) 6 -
          controlledDrift p α (extendControl tf v s) (y s) 6| ≤ 0
      rw [← er_apply, ← er_apply, er_controlledDrift, er_controlledDrift, sub_self, abs_zero]
    · change |controlledDrift p α (extendControl tf u s) (y s) 7 -
          controlledDrift p α (extendControl tf v s) (y s) 7| ≤ 0
      rw [← ir_apply, ← ir_apply, ir_controlledDrift, ir_controlledDrift, sub_self, abs_zero]
  let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
  let Rm := p.β3 ^ α * m 7 / NrMin
  have hcoord : ∀ i : Fin 8, ‖X i - Y i‖ ≤
      K * (∑ j : Fin 8, controlDriftMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ + cCtrl i) := by
    rcases MonkeypoxRates.isNonneg_iff.mp hp with
      ⟨_, _, hβ1, hβ2, hβ3, hα1p, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
    have rβ1 := Real.rpow_nonneg hβ1 α; have rβ2 := Real.rpow_nonneg hβ2 α
    have rβ3 := Real.rpow_nonneg hβ3 α; have rα1 := Real.rpow_nonneg hα1p α
    have rα2 := Real.rpow_nonneg hα2 α; have rα3 := Real.rpow_nonneg hα3 α
    have rφ := Real.rpow_nonneg hφ α; have rτ := Real.rpow_nonneg hτ α
    have rγ := Real.rpow_nonneg hγ α; have rμh := Real.rpow_nonneg hμh α
    have rμr := Real.rpow_nonneg hμr α; have rδh := Real.rpow_nonneg hδh α
    have rδr := Real.rpow_nonneg hδr α
    have hHm_nn : 0 ≤ Hm := div_nonneg (add_nonneg (mul_nonneg rβ1 (hm_nn 7))
      (mul_nonneg rβ2 (hm_nn 2))) hNh.le
    have hRm_nn : 0 ≤ Rm := div_nonneg (mul_nonneg rβ3 (hm_nn 7)) hNr.le
    have hcoord_state : ∀ s ∈ Icc (0 : ℝ) tf, ∀ i : Fin 8,
        |controlledDrift p α (extendControl tf u s) (x s) i -
          controlledDrift p α (extendControl tf u s) (y s) i| ≤
        ∑ j : Fin 8, controlDriftMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ := by
      intro s hs
      have hxs := hX_mem s hs; have hys := hY_mem s hs
      have hxnn := mem_nonnegRegion_iff_forall.mp hxs.1
      have hynn := mem_nonnegRegion_iff_forall.mp hys.1
      have hd : ∀ j : Fin 8, |x s j - y s j| ≤ ‖X j - Y j‖ := fun j ↦ by
        simpa only [x, y, TrajectorySpace.toStatePath_apply X hs j,
          TrajectorySpace.toStatePath_apply Y hs j, ContinuousMap.sub_apply,
          Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (X j - Y j) ⟨s, hs⟩
      let Λh : EuclideanSpace ℝ (Fin 8) → ℝ :=
        fun z ↦ (p.β1 ^ α * ir z + p.β2 ^ α * ih z) * sh z / totalHuman z
      let Λr : EuclideanSpace ℝ (Fin 8) → ℝ :=
        fun z ↦ p.β3 ^ α * sr z * ir z / totalRodent z
      have hΛh_le : |Λh (x s) - Λh (y s)| ≤
          Hm * (‖X 0 - Y 0‖ + ‖X 1 - Y 1‖ + ‖X 2 - Y 2‖ + ‖X 3 - Y 3‖ + ‖X 4 - Y 4‖) +
            p.β2 ^ α * ‖X 2 - Y 2‖ + p.β1 ^ α * ‖X 7 - Y 7‖ := by
        let Ax := x s 1 + x s 2 + x s 3 + x s 4
        let Ay := y s 1 + y s 2 + y s 3 + y s 4
        have hNhx : totalHuman (x s) = x s 0 + Ax := by
          rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; dsimp [Ax]; ring
        have hNhy : totalHuman (y s) = y s 0 + Ay := by
          rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; dsimp [Ay]; ring
        have hinc := abs_frac_sub_le_opt
          (Bx := p.β1 ^ α * x s 7 + p.β2 ^ α * x s 2) (By := p.β1 ^ α * y s 7 + p.β2 ^ α * y s 2)
          (Bmax := p.β1 ^ α * m 7 + p.β2 ^ α * m 2)
          (hxnn 0) (hynn 0) (by dsimp [Ax]; linarith [hxnn 1, hxnn 2, hxnn 3, hxnn 4])
          (by dsimp [Ay]; linarith [hynn 1, hynn 2, hynn 3, hynn 4])
          (add_nonneg (mul_nonneg rβ1 (hynn 7)) (mul_nonneg rβ2 (hynn 2)))
          (add_le_add (mul_le_mul_of_nonneg_left (hys.2.2.2 7) rβ1)
            (mul_le_mul_of_nonneg_left (hys.2.2.2 2) rβ2))
          hNh (hNhx ▸ hxs.2.1) (hNhy ▸ hys.2.1)
        have hrew : Λh (x s) - Λh (y s) = (p.β1 ^ α * x s 7 + p.β2 ^ α * x s 2) * x s 0 /
            (x s 0 + Ax) - (p.β1 ^ α * y s 7 + p.β2 ^ α * y s 2) * y s 0 / (y s 0 + Ay) := by
          dsimp [Λh]; rw [sh_apply, sh_apply, ih_apply, ih_apply, ir_apply, ir_apply, hNhx, hNhy]
        have hBd : |(p.β1 ^ α * x s 7 + p.β2 ^ α * x s 2) -
            (p.β1 ^ α * y s 7 + p.β2 ^ α * y s 2)| ≤
            p.β1 ^ α * ‖X 7 - Y 7‖ + p.β2 ^ α * ‖X 2 - Y 2‖ := by
          rw [show (p.β1 ^ α * x s 7 + p.β2 ^ α * x s 2) -
              (p.β1 ^ α * y s 7 + p.β2 ^ α * y s 2) =
              p.β1 ^ α * (x s 7 - y s 7) + p.β2 ^ α * (x s 2 - y s 2) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg rβ1, abs_of_nonneg rβ2]
          exact add_le_add (mul_le_mul_of_nonneg_left (hd 7) rβ1)
            (mul_le_mul_of_nonneg_left (hd 2) rβ2)
        have hAd : |Ax - Ay| ≤ ‖X 1 - Y 1‖ + ‖X 2 - Y 2‖ + ‖X 3 - Y 3‖ + ‖X 4 - Y 4‖ := by
          rw [show Ax - Ay = (x s 1 - y s 1) + (x s 2 - y s 2) +
              (x s 3 - y s 3) + (x s 4 - y s 4) by dsimp [Ax, Ay]; ring]
          have h1 := abs_add_le ((x s 1 - y s 1) + (x s 2 - y s 2) + (x s 3 - y s 3))
            (x s 4 - y s 4)
          have h2 := abs_add_le ((x s 1 - y s 1) + (x s 2 - y s 2)) (x s 3 - y s 3)
          have h3 := abs_add_le (x s 1 - y s 1) (x s 2 - y s 2)
          linarith [hd 1, hd 2, hd 3, hd 4]
        rw [hrew]; dsimp [Hm] at hHm_nn ⊢
        linarith [hd 0, mul_le_mul_of_nonneg_left (add_le_add (hd 0) hAd) hHm_nn]
      have hΛr_le : |Λr (x s) - Λr (y s)| ≤
          Rm * (‖X 5 - Y 5‖ + ‖X 6 - Y 6‖ + ‖X 7 - Y 7‖) + p.β3 ^ α * ‖X 7 - Y 7‖ := by
        let Ax := x s 6 + x s 7; let Ay := y s 6 + y s 7
        have hNrx : totalRodent (x s) = x s 5 + Ax := by
          rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; dsimp [Ax]; ring
        have hNry : totalRodent (y s) = y s 5 + Ay := by
          rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; dsimp [Ay]; ring
        have hinc := abs_frac_sub_le_opt
          (Bx := p.β3 ^ α * x s 7) (By := p.β3 ^ α * y s 7) (Bmax := p.β3 ^ α * m 7)
          (hxnn 5) (hynn 5) (by dsimp [Ax]; linarith [hxnn 6, hxnn 7])
          (by dsimp [Ay]; linarith [hynn 6, hynn 7])
          (mul_nonneg rβ3 (hynn 7)) (mul_le_mul_of_nonneg_left (hys.2.2.2 7) rβ3)
          hNr (hNrx ▸ hxs.2.2.1) (hNry ▸ hys.2.2.1)
        have hrew : Λr (x s) - Λr (y s) = (p.β3 ^ α * x s 7) * x s 5 / (x s 5 + Ax) -
            (p.β3 ^ α * y s 7) * y s 5 / (y s 5 + Ay) := by
          dsimp [Λr]; rw [sr_apply, sr_apply, ir_apply, ir_apply, hNrx, hNry]; ring
        have hBd : |p.β3 ^ α * x s 7 - p.β3 ^ α * y s 7| ≤ p.β3 ^ α * ‖X 7 - Y 7‖ := by
          rw [← mul_sub, abs_mul, abs_of_nonneg rβ3]
          exact mul_le_mul_of_nonneg_left (hd 7) rβ3
        have hAd : |Ax - Ay| ≤ ‖X 6 - Y 6‖ + ‖X 7 - Y 7‖ := by
          rw [show Ax - Ay = (x s 6 - y s 6) + (x s 7 - y s 7) by dsimp [Ax, Ay]; ring]
          exact (abs_add_le _ _).trans (add_le_add (hd 6) (hd 7))
        rw [hrew]; dsimp [Rm] at hRm_nn ⊢
        linarith [hd 5, mul_le_mul_of_nonneg_left (add_le_add (hd 5) hAd) hRm_nn]
      have hub := hu_bdd s hs
      refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← sh_apply, ← sh_apply]
        have hdiff : sh (controlledDrift p α (extendControl tf u s) (x s)) -
            sh (controlledDrift p α (extendControl tf u s) (y s)) =
            -(Λh (x s) - Λh (y s)) - (p.μh ^ α + extendControl tf u s 0) * (x s 0 - y s 0) +
              p.φ ^ α * (x s 3 - y s 3) := by
          dsimp [Λh]; rw [sh_controlledDrift, sh_controlledDrift, sh_apply, sh_apply,
            qh_apply, qh_apply]; ring
        rw [hdiff]
        have h1 := abs_add_le (-(Λh (x s) - Λh (y s)) -
            (p.μh ^ α + extendControl tf u s 0) * (x s 0 - y s 0)) (p.φ ^ α * (x s 3 - y s 3))
        have h2 := abs_sub (-(Λh (x s) - Λh (y s)))
            ((p.μh ^ α + extendControl tf u s 0) * (x s 0 - y s 0))
        rw [abs_mul, abs_of_nonneg rφ] at h1
        rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg rμh (hub 0).1)] at h2
        have hb0 : (p.μh ^ α + extendControl tf u s 0) * |x s 0 - y s 0| ≤
            (p.μh ^ α + uMax 0) * ‖X 0 - Y 0‖ :=
          mul_le_mul (by linarith [(hub 0).2]) (hd 0) (abs_nonneg _)
            (add_nonneg rμh (huMax_nn 0))
        have hb3 : p.φ ^ α * |x s 3 - y s 3| ≤ p.φ ^ α * ‖X 3 - Y 3‖ :=
          mul_le_mul_of_nonneg_left (hd 3) rφ
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← eh_apply, ← eh_apply]
        have hdiff : eh (controlledDrift p α (extendControl tf u s) (x s)) -
            eh (controlledDrift p α (extendControl tf u s) (y s)) =
            (Λh (x s) - Λh (y s)) - (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (x s 1 - y s 1) := by
          dsimp [Λh]; rw [eh_controlledDrift, eh_controlledDrift, eh_apply, eh_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (Λh (x s) - Λh (y s))
          ((p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * (x s 1 - y s 1))
        have hα12μ : 0 ≤ p.α1 ^ α + p.α2 ^ α + p.μh ^ α := add_nonneg (add_nonneg rα1 rα2) rμh
        rw [abs_mul, abs_of_nonneg hα12μ] at h1
        have hb1 : (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * |x s 1 - y s 1| ≤
            (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) * ‖X 1 - Y 1‖ :=
          mul_le_mul_of_nonneg_left (hd 1) hα12μ
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← ih_apply, ← ih_apply]
        have hdiff : ih (controlledDrift p α (extendControl tf u s) (x s)) -
            ih (controlledDrift p α (extendControl tf u s) (y s)) =
            p.α1 ^ α * (x s 1 - y s 1) - (p.μh ^ α + p.δh ^ α + p.γ ^ α +
              extendControl tf u s 1 + extendControl tf u s 2) * (x s 2 - y s 2) := by
          rw [ih_controlledDrift, ih_controlledDrift, eh_apply, eh_apply, ih_apply, ih_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (p.α1 ^ α * (x s 1 - y s 1)) ((p.μh ^ α + p.δh ^ α + p.γ ^ α +
            extendControl tf u s 1 + extendControl tf u s 2) * (x s 2 - y s 2))
        have hμδγ : 0 ≤ p.μh ^ α + p.δh ^ α + p.γ ^ α := add_nonneg (add_nonneg rμh rδh) rγ
        rw [abs_mul, abs_mul, abs_of_nonneg rα1,
          abs_of_nonneg (add_nonneg (add_nonneg hμδγ (hub 1).1) (hub 2).1)] at h1
        have hb1 := mul_le_mul_of_nonneg_left (hd 1) rα1
        have hb2 : (p.μh ^ α + p.δh ^ α + p.γ ^ α + extendControl tf u s 1 +
            extendControl tf u s 2) * |x s 2 - y s 2| ≤
            (p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2) * ‖X 2 - Y 2‖ :=
          mul_le_mul (by linarith [(hub 1).2, (hub 2).2]) (hd 2) (abs_nonneg _)
            (add_nonneg (add_nonneg hμδγ (huMax_nn 1)) (huMax_nn 2))
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← qh_apply, ← qh_apply]
        have hdiff : qh (controlledDrift p α (extendControl tf u s) (x s)) -
            qh (controlledDrift p α (extendControl tf u s) (y s)) =
            p.α2 ^ α * (x s 1 - y s 1) + extendControl tf u s 2 * (x s 2 - y s 2) -
              (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * (x s 3 - y s 3) := by
          rw [qh_controlledDrift, qh_controlledDrift, eh_apply, eh_apply, ih_apply, ih_apply,
            qh_apply, qh_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (p.α2 ^ α * (x s 1 - y s 1) + extendControl tf u s 2 * (x s 2 - y s 2))
          ((p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * (x s 3 - y s 3))
        have h2 := abs_add_le (p.α2 ^ α * (x s 1 - y s 1))
          (extendControl tf u s 2 * (x s 2 - y s 2))
        have hφτμδ : 0 ≤ p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α :=
          add_nonneg (add_nonneg (add_nonneg rφ rτ) rμh) rδh
        rw [abs_mul, abs_of_nonneg hφτμδ] at h1
        rw [abs_mul, abs_mul, abs_of_nonneg rα2, abs_of_nonneg (hub 2).1] at h2
        have hb1 := mul_le_mul_of_nonneg_left (hd 1) rα2
        have hb2 : extendControl tf u s 2 * |x s 2 - y s 2| ≤ uMax 2 * ‖X 2 - Y 2‖ :=
          mul_le_mul (hub 2).2 (hd 2) (abs_nonneg _) (huMax_nn 2)
        have hb3 := mul_le_mul_of_nonneg_left (hd 3) hφτμδ
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← rh_apply, ← rh_apply]
        have hdiff : rh (controlledDrift p α (extendControl tf u s) (x s)) -
            rh (controlledDrift p α (extendControl tf u s) (y s)) =
            extendControl tf u s 0 * (x s 0 - y s 0) +
              (p.γ ^ α + extendControl tf u s 1) * (x s 2 - y s 2) +
              p.τ ^ α * (x s 3 - y s 3) - p.μh ^ α * (x s 4 - y s 4) := by
          rw [rh_controlledDrift, rh_controlledDrift, sh_apply, sh_apply, ih_apply, ih_apply,
            qh_apply, qh_apply, rh_apply, rh_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (extendControl tf u s 0 * (x s 0 - y s 0) +
            (p.γ ^ α + extendControl tf u s 1) * (x s 2 - y s 2) + p.τ ^ α * (x s 3 - y s 3))
            (p.μh ^ α * (x s 4 - y s 4))
        have h2 := abs_add_le (extendControl tf u s 0 * (x s 0 - y s 0) +
            (p.γ ^ α + extendControl tf u s 1) * (x s 2 - y s 2)) (p.τ ^ α * (x s 3 - y s 3))
        have h3 := abs_add_le (extendControl tf u s 0 * (x s 0 - y s 0))
            ((p.γ ^ α + extendControl tf u s 1) * (x s 2 - y s 2))
        rw [abs_mul, abs_of_nonneg rμh] at h1
        rw [abs_mul, abs_of_nonneg rτ] at h2
        rw [abs_mul, abs_mul, abs_of_nonneg (hub 0).1,
          abs_of_nonneg (add_nonneg rγ (hub 1).1)] at h3
        have hb0 := mul_le_mul (hub 0).2 (hd 0) (abs_nonneg _) (huMax_nn 0)
        have hb2 : (p.γ ^ α + extendControl tf u s 1) * |x s 2 - y s 2| ≤
            (p.γ ^ α + uMax 1) * ‖X 2 - Y 2‖ :=
          mul_le_mul (by linarith [(hub 1).2]) (hd 2) (abs_nonneg _) (add_nonneg rγ (huMax_nn 1))
        have hb3 := mul_le_mul_of_nonneg_left (hd 3) rτ
        have hb4 := mul_le_mul_of_nonneg_left (hd 4) rμh
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← sr_apply, ← sr_apply]
        have hdiff : sr (controlledDrift p α (extendControl tf u s) (x s)) -
            sr (controlledDrift p α (extendControl tf u s) (y s)) =
            -(Λr (x s) - Λr (y s)) - p.μr ^ α * (x s 5 - y s 5) := by
          dsimp [Λr]; rw [sr_controlledDrift, sr_controlledDrift, sr_apply, sr_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (-(Λr (x s) - Λr (y s))) (p.μr ^ α * (x s 5 - y s 5))
        rw [abs_neg, abs_mul, abs_of_nonneg rμr] at h1
        have hb5 := mul_le_mul_of_nonneg_left (hd 5) rμr
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← er_apply, ← er_apply]
        have hdiff : er (controlledDrift p α (extendControl tf u s) (x s)) -
            er (controlledDrift p α (extendControl tf u s) (y s)) =
            (Λr (x s) - Λr (y s)) - (p.μr ^ α + p.α3 ^ α) * (x s 6 - y s 6) := by
          dsimp [Λr]; rw [er_controlledDrift, er_controlledDrift, er_apply, er_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (Λr (x s) - Λr (y s)) ((p.μr ^ α + p.α3 ^ α) * (x s 6 - y s 6))
        rw [abs_mul, abs_of_nonneg (add_nonneg rμr rα3)] at h1
        have hb6 := mul_le_mul_of_nonneg_left (hd 6) (add_nonneg rμr rα3)
        linarith
      · rw [Fin.sum_univ_eight]; dsimp [controlDriftMatrix]
        rw [← ir_apply, ← ir_apply]
        have hdiff : ir (controlledDrift p α (extendControl tf u s) (x s)) -
            ir (controlledDrift p α (extendControl tf u s) (y s)) =
            p.α3 ^ α * (x s 6 - y s 6) - (p.μr ^ α + p.δr ^ α) * (x s 7 - y s 7) := by
          rw [ir_controlledDrift, ir_controlledDrift, er_apply, er_apply, ir_apply, ir_apply]; ring
        rw [hdiff]
        have h1 := abs_sub (p.α3 ^ α * (x s 6 - y s 6)) ((p.μr ^ α + p.δr ^ α) * (x s 7 - y s 7))
        rw [abs_mul, abs_mul, abs_of_nonneg rα3, abs_of_nonneg (add_nonneg rμr rδr)] at h1
        have hb6 := mul_le_mul_of_nonneg_left (hd 6) rα3
        have hb7 := mul_le_mul_of_nonneg_left (hd 7) (add_nonneg rμr rδr)
        linarith
    intro i
    let Mi := ∑ j : Fin 8, controlDriftMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ + cCtrl i
    have hMi_nn : 0 ≤ Mi := add_nonneg
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (controlDriftMatrix_nonneg hp hm_nn hNh hNr huMax_nn i j) (norm_nonneg _))
      (hcCtrl_nn i)
    rw [ContinuousMap.norm_le _ (mul_nonneg hK_nn hMi_nn)]
    intro ⟨t, ht⟩
    have hdiff_t : (X i - Y i) ⟨t, ht⟩ = MeasureTheory.abIntegral α B 0
        (fun s ↦ controlledDrift p α (extendControl tf u s) (x s) i -
          controlledDrift p α (extendControl tf v s) (y s) i) t := by
      have hX_t := (isControlledABVolterraSolution_iff.mp hX_sol).2 t ht
      have hY_t := (isControlledABVolterraSolution_iff.mp hY_sol).2 t ht
      have heq1 : (X i - Y i) ⟨t, ht⟩ = (EuclideanSpace.proj i) (x t - y t) := by
        simp [x, y, TrajectorySpace.toStatePath_apply _ ht i]
      have hsub_ab : x t - y t =
          MeasureTheory.abIntegral α B 0
            (fun s ↦ controlledDrift p α (extendControl tf u s) (x s) -
              controlledDrift p α (extendControl tf v s) (y s)) t := by
        dsimp only [x, y]
        rw [hX_t, hY_t, add_sub_add_left_eq_sub, ← MeasureTheory.abIntegral_sub
          ((hux_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0)
          ((hvy_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0)]
        rfl
      have heq_sub : (fun s ↦ controlledDrift p α (extendControl tf u s) (x s) -
          controlledDrift p α (extendControl tf v s) (y s)) =
          (fun s ↦ controlledDrift p α (extendControl tf u s) (x s)) -
          (fun s ↦ controlledDrift p α (extendControl tf v s) (y s)) := rfl
      rw [heq1, hsub_ab, heq_sub, ← clm_comp_abIntegral_of_continuousOn (EuclideanSpace.proj i) hα0
        ((hux_cont.sub hvy_cont).mono (Icc_subset_Icc_right ht.2))]
      rfl
    change |(X i - Y i) ⟨t, ht⟩| ≤ K * Mi
    rw [hdiff_t]
    refine abs_abIntegral_le_opt hα0 hα1 hB ht hMi_nn fun s hs ↦ ?_
    exact (abs_sub_le (controlledDrift p α (extendControl tf u s) (x s) i)
        (controlledDrift p α (extendControl tf u s) (y s) i)
        (controlledDrift p α (extendControl tf v s) (y s) i)).trans
      (add_le_add (hcoord_state s hs i) (hctrl_coord s hs i))
  have hsum : ‖X - Y‖ ≤ q * ‖X - Y‖ + K * (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
    calc ‖X - Y‖
        = ∑ i : Fin 8, ‖(X - Y) i‖ := TrajectorySpace.norm_eq_sum tf (X - Y)
      _ = ∑ i : Fin 8, ‖X i - Y i‖ := rfl
      _ ≤ ∑ i : Fin 8, K *
            (∑ j : Fin 8, controlDriftMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ +
              cCtrl i) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = K * (∑ i : Fin 8, ∑ j : Fin 8,
            controlDriftMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖) +
            K * ∑ i : Fin 8, cCtrl i := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ = ∑ j : Fin 8, (K * coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖X j - Y j‖ +
            K * (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
          congr 1
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_mul, sum_controlDriftMatrix_eq, mul_assoc]
          · rw [hcCtrl_sum]; ring
      _ ≤ ∑ j : Fin 8, q * ‖X j - Y j‖ + K * (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
          refine add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hLmax j) hK_nn) (norm_nonneg _)) le_rfl
      _ = q * (∑ j : Fin 8, ‖(X - Y) j‖) + K * (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
          rw [← Finset.mul_sum]; rfl
      _ = q * ‖X - Y‖ + K * (2 * m 0 + 4 * m 2) * ‖u - v‖ := by
          rw [← TrajectorySpace.norm_eq_sum]
  have h1q : 0 < 1 - q := sub_pos.mpr hcontr
  have h1q_mul : (1 - q) * ‖X - Y‖ ≤ (K * (2 * m 0 + 4 * m 2)) * ‖u - v‖ := by linarith
  calc ‖X - Y‖ ≤ (K * (2 * m 0 + 4 * m 2)) * ‖u - v‖ / (1 - q) :=
        (le_div_iff₀' h1q).mpr h1q_mul
    _ = (K * (2 * m 0 + 4 * m 2) / (1 - q)) * ‖u - v‖ := by ring

private lemma objectiveFunctional_sub_abs_le {tf : ℝ} {w : Fin 3 → ℝ}
    {u v : C(Icc (0 : ℝ) tf, Fin 3 → ℝ)} {X Y : TrajectorySpace tf}
    (htf : 0 ≤ tf)
    (hu_box : ∀ t : Icc (0 : ℝ) tf, u t ∈ controlBox)
    (hv_box : ∀ t : Icc (0 : ℝ) tf, v t ∈ controlBox) :
    |objectiveFunctional tf w (TrajectorySpace.toStatePath tf X) (extendControl tf u) -
        objectiveFunctional tf w (TrajectorySpace.toStatePath tf Y) (extendControl tf v)| ≤
      tf * (2 * ‖X - Y‖ + (|w 0| + |w 1| + |w 2|) * ‖u - v‖) := by
  let x := TrajectorySpace.toStatePath tf X
  let y := TrajectorySpace.toStatePath tf Y
  have hcont_u : ContinuousOn (fun t ↦ controlLagrangian w (x t) (extendControl tf u t))
      (Icc 0 tf) := by
    have hc : ContinuousOn (fun t ↦ ihCLM (x t) + ehCLM (x t) +
        (w 0 / 2 * (extendControl tf u t 0) ^ 2 + w 1 / 2 * (extendControl tf u t 1) ^ 2 +
          w 2 / 2 * (extendControl tf u t 2) ^ 2)) (Icc 0 tf) :=
      ((ihCLM.continuous.comp_continuousOn (TrajectorySpace.continuousOn_toStatePath tf X)).add
        (ehCLM.continuous.comp_continuousOn (TrajectorySpace.continuousOn_toStatePath tf X))).add
        (((continuousOn_const.mul
            (((continuous_apply 0).comp_continuousOn (continuousOn_extendControl u)).pow 2)).add
          (continuousOn_const.mul
            (((continuous_apply 1).comp_continuousOn (continuousOn_extendControl u)).pow 2))).add
          (continuousOn_const.mul
            (((continuous_apply 2).comp_continuousOn (continuousOn_extendControl u)).pow 2)))
    exact hc.congr fun t _ ↦ by
      simp only [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]; ring
  have hcont_v : ContinuousOn (fun t ↦ controlLagrangian w (y t) (extendControl tf v t))
      (Icc 0 tf) := by
    have hc : ContinuousOn (fun t ↦ ihCLM (y t) + ehCLM (y t) +
        (w 0 / 2 * (extendControl tf v t 0) ^ 2 + w 1 / 2 * (extendControl tf v t 1) ^ 2 +
          w 2 / 2 * (extendControl tf v t 2) ^ 2)) (Icc 0 tf) :=
      ((ihCLM.continuous.comp_continuousOn (TrajectorySpace.continuousOn_toStatePath tf Y)).add
        (ehCLM.continuous.comp_continuousOn (TrajectorySpace.continuousOn_toStatePath tf Y))).add
        (((continuousOn_const.mul
            (((continuous_apply 0).comp_continuousOn (continuousOn_extendControl v)).pow 2)).add
          (continuousOn_const.mul
            (((continuous_apply 1).comp_continuousOn (continuousOn_extendControl v)).pow 2))).add
          (continuousOn_const.mul
            (((continuous_apply 2).comp_continuousOn (continuousOn_extendControl v)).pow 2)))
    exact hc.congr fun t _ ↦ by
      simp only [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]; ring
  have hI1 : IntervalIntegrable (fun t ↦ controlLagrangian w (x t) (extendControl tf u t))
      volume 0 tf := hcont_u.intervalIntegrable_of_Icc htf
  have hI2 : IntervalIntegrable (fun t ↦ controlLagrangian w (y t) (extendControl tf v t))
      volume 0 tf := hcont_v.intervalIntegrable_of_Icc htf
  have hsub_int : objectiveFunctional tf w x (extendControl tf u) -
      objectiveFunctional tf w y (extendControl tf v) =
      ∫ t in (0 : ℝ)..tf,
        (controlLagrangian w (x t) (extendControl tf u t) -
          controlLagrangian w (y t) (extendControl tf v t)) := by
    rw [objectiveFunctional_apply, objectiveFunctional_apply,
      ← intervalIntegral.integral_sub hI1 hI2]
  have hpt : ∀ t ∈ Set.uIoc 0 tf,
      ‖controlLagrangian w (x t) (extendControl tf u t) -
        controlLagrangian w (y t) (extendControl tf v t)‖ ≤
        2 * ‖X - Y‖ + (|w 0| + |w 1| + |w 2|) * ‖u - v‖ := fun t ht ↦ by
    have ht_icc : t ∈ Icc (0 : ℝ) tf := (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le htf).subset) ht
    have hdx : ∀ i : Fin 8, |x t i - y t i| ≤ ‖X - Y‖ := fun i ↦ by
      have h1 : |x t i - y t i| ≤ ‖X i - Y i‖ := by
        simpa only [x, y, TrajectorySpace.toStatePath_apply _ ht_icc i, ContinuousMap.sub_apply,
          Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (X i - Y i) ⟨t, ht_icc⟩
      exact h1.trans (by
        rw [TrajectorySpace.norm_eq_sum]
        exact Finset.single_le_sum (fun j _ ↦ norm_nonneg ((X - Y) j)) (Finset.mem_univ i))
    have hdih : |ih (x t) - ih (y t)| ≤ ‖X - Y‖ := by rw [ih_apply, ih_apply]; exact hdx 2
    have hdeh : |eh (x t) - eh (y t)| ≤ ‖X - Y‖ := by rw [eh_apply, eh_apply]; exact hdx 1
    have hdu : ∀ k : Fin 3,
        |w k / 2 * ((extendControl tf u t k) ^ 2 - (extendControl tf v t k) ^ 2)| ≤
          |w k| * ‖u - v‖ := fun k ↦ by
      have hu_mem := mem_controlBox_iff.mp (hu_box ⟨t, ht_icc⟩) k
      have hv_mem := mem_controlBox_iff.mp (hv_box ⟨t, ht_icc⟩) k
      rw [extendControl_apply_mem u ht_icc, extendControl_apply_mem v ht_icc]
      have hsum_bd : |u ⟨t, ht_icc⟩ k + v ⟨t, ht_icc⟩ k| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hu_mem.1, hu_mem.2, hv_mem.1, hv_mem.2]
      have hdiff_bd : |u ⟨t, ht_icc⟩ k - v ⟨t, ht_icc⟩ k| ≤ ‖u - v‖ := by
        have h1 : |u ⟨t, ht_icc⟩ k - v ⟨t, ht_icc⟩ k| ≤ ‖u ⟨t, ht_icc⟩ - v ⟨t, ht_icc⟩‖ := by
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using
            norm_le_pi_norm (u ⟨t, ht_icc⟩ - v ⟨t, ht_icc⟩) k
        exact h1.trans (ContinuousMap.norm_coe_le_norm (u - v) ⟨t, ht_icc⟩)
      have hsq : (u ⟨t, ht_icc⟩ k) ^ 2 - (v ⟨t, ht_icc⟩ k) ^ 2 =
          (u ⟨t, ht_icc⟩ k + v ⟨t, ht_icc⟩ k) * (u ⟨t, ht_icc⟩ k - v ⟨t, ht_icc⟩ k) := by ring
      rw [hsq, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul]
      calc |w k| / 2 * (|u ⟨t, ht_icc⟩ k + v ⟨t, ht_icc⟩ k| * |u ⟨t, ht_icc⟩ k - v ⟨t, ht_icc⟩ k|)
          ≤ |w k| / 2 * (2 * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum_bd hdiff_bd (abs_nonneg _) (by norm_num))
              (div_nonneg (abs_nonneg _) (by norm_num))
        _ = |w k| * ‖u - v‖ := by ring
    have heq : controlLagrangian w (x t) (extendControl tf u t) -
        controlLagrangian w (y t) (extendControl tf v t) =
        (ih (x t) - ih (y t)) + (eh (x t) - eh (y t)) +
          w 0 / 2 * ((extendControl tf u t 0) ^ 2 - (extendControl tf v t 0) ^ 2) +
          w 1 / 2 * ((extendControl tf u t 1) ^ 2 - (extendControl tf v t 1) ^ 2) +
          w 2 / 2 * ((extendControl tf u t 2) ^ 2 - (extendControl tf v t 2) ^ 2) := by
      simp only [controlLagrangian_apply]; ring
    rw [Real.norm_eq_abs, heq]
    have ht1 := abs_add_le ((ih (x t) - ih (y t)) + (eh (x t) - eh (y t)))
      (w 0 / 2 * ((extendControl tf u t 0) ^ 2 - (extendControl tf v t 0) ^ 2))
    have ht2 := abs_add_le (ih (x t) - ih (y t)) (eh (x t) - eh (y t))
    have ht3 := abs_add_le
      ((ih (x t) - ih (y t)) + (eh (x t) - eh (y t)) +
        w 0 / 2 * ((extendControl tf u t 0) ^ 2 - (extendControl tf v t 0) ^ 2))
      (w 1 / 2 * ((extendControl tf u t 1) ^ 2 - (extendControl tf v t 1) ^ 2))
    have ht4 := abs_add_le
      ((ih (x t) - ih (y t)) + (eh (x t) - eh (y t)) +
        w 0 / 2 * ((extendControl tf u t 0) ^ 2 - (extendControl tf v t 0) ^ 2) +
        w 1 / 2 * ((extendControl tf u t 1) ^ 2 - (extendControl tf v t 1) ^ 2))
      (w 2 / 2 * ((extendControl tf u t 2) ^ 2 - (extendControl tf v t 2) ^ 2))
    linarith [hdu 0, hdu 1, hdu 2]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [← hsub_int, Real.norm_eq_abs, sub_zero, abs_of_nonneg htf] at hbd
  linarith

/-- **Repaired optimal-control existence theorem**: for any compact nonempty subset
$K \subseteq C([0, t_f], [0, 9/10]^3)$ of continuous admissible controls (such as
`lipschitzControlCompactSet tf Lu`) satisfying the coupled AB-Volterra closed-ball contraction and
cylinder self-map hypotheses uniformly across $u \in K$, the controlled AB-Volterra objective
$u \mapsto J(X_u, \mathrm{extendControl}\,t_f\,u)$ is Lipschitz continuous on $K$ and attains a
global minimum at some $(u^*, X^*) \in K \times \mathrm{closedBall}\,X_0\,r$. -/
theorem exists_optimal_control_of_compact_controls {p : MonkeypoxRates} {α B tf r Lmax : ℝ}
    {m gMax : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax w : Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {K : Set C(Icc (0 : ℝ) tf, Fin 3 → ℝ)}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (htf : 0 ≤ tf) (hr : 0 ≤ r)
    (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hK_compact : IsCompact K) (hK_ne : K.Nonempty)
    (hK_box : ∀ u ∈ K, ∀ t : Icc (0 : ℝ) tf, u t ∈ controlBox)
    (huMax : ∀ k : Fin 3, 9 / 10 ≤ uMax k)
    (hball_cyl : ∀ X ∈ Metric.closedBall (TrajectorySpace.const tf x₀) r,
      ∀ t ∈ Icc (0 : ℝ) tf, TrajectorySpace.toStatePath tf X t ∈ CylinderSet m NhMin NrMin)
    (hgMax_nn : ∀ i : Fin 8, 0 ≤ gMax i)
    (hgMax : ∀ u ∈ K, ∀ t ∈ Icc (0 : ℝ) tf, ∀ x ∈ CylinderSet m NhMin NrMin, ∀ i : Fin 8,
      |controlledDrift p α (extendControl tf u t) x i| ≤ gMax i)
    (hself : ((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * (∑ i : Fin 8, gMax i) ≤ r)
    (hLmax_nn : 0 ≤ Lmax)
    (hLmax : ∀ j : Fin 8, coupledLipschitzConst p α m NhMin NrMin uMax j ≤ Lmax)
    (hcontr : ((1 - α) / B + tf ^ α / (B * Real.Gamma α)) * Lmax < 1) :
    ∃ uStar ∈ K, ∃ Xstar ∈ Metric.closedBall (TrajectorySpace.const tf x₀) r,
      IsControlledABVolterraSolution p α B tf (extendControl tf uStar) x₀
        (TrajectorySpace.toStatePath tf Xstar) ∧
      (∀ t ∈ Icc (0 : ℝ) tf,
        TrajectorySpace.toStatePath tf Xstar t ∈ CylinderSet m NhMin NrMin) ∧
      ∀ u ∈ K, ∀ X ∈ Metric.closedBall (TrajectorySpace.const tf x₀) r,
        IsControlledABVolterraSolution p α B tf (extendControl tf u) x₀
          (TrajectorySpace.toStatePath tf X) →
        objectiveFunctional tf w (TrajectorySpace.toStatePath tf Xstar) (extendControl tf uStar) ≤
          objectiveFunctional tf w (TrajectorySpace.toStatePath tf X) (extendControl tf u) := by
  classical
  have hsol_u : ∀ u : K, ∃ Xstar ∈ Metric.closedBall (TrajectorySpace.const tf x₀) r,
      IsControlledABVolterraSolution p α B tf (extendControl tf u.1) x₀
        (TrajectorySpace.toStatePath tf Xstar) ∧
      (∀ t ∈ Icc (0 : ℝ) tf, TrajectorySpace.toStatePath tf Xstar t ∈ CylinderSet m NhMin NrMin) ∧
      (∀ Y ∈ Metric.closedBall (TrajectorySpace.const tf x₀) r,
        IsControlledABVolterraSolution p α B tf (extendControl tf u.1) x₀
          (TrajectorySpace.toStatePath tf Y) → Y = Xstar) := fun u ↦ by
    have hu_bdd : ∀ t ∈ Icc (0 : ℝ) tf, ∀ k : Fin 3,
        0 ≤ extendControl tf u.1 t k ∧ extendControl tf u.1 t k ≤ uMax k := fun t ht k ↦ by
      rw [extendControl_apply_mem u.1 ht]
      have hk := mem_controlBox_iff.mp (hK_box u.1 u.2 ⟨t, ht⟩) k
      exact ⟨hk.1, hk.2.trans (huMax k)⟩
    obtain ⟨Xstar, hX_ball, hX_sol, hX_cyl, hX_uniq, -, -, -⟩ :=
      exists_controlledABVolterraSolution_on_ball hp hα0 hα1 hB htf hr hNh hNr
        (continuousOn_extendControl u.1) hu_bdd hball_cyl hgMax_nn (hgMax u.1 u.2) hself hLmax_nn
        hLmax hcontr
    exact ⟨Xstar, hX_ball, hX_sol, hX_cyl, hX_uniq⟩
  choose solOf hsol_ball hsol_eq hsol_cyl hsol_uniq using hsol_u
  let Jof : C(Icc (0 : ℝ) tf, Fin 3 → ℝ) → ℝ := fun u ↦
    if hu : u ∈ K then
      objectiveFunctional tf w (TrajectorySpace.toStatePath tf (solOf ⟨u, hu⟩))
        (extendControl tf u)
    else 0
  let kappa : ℝ := ((1 - α) / B + tf ^ α / (B * Real.Gamma α))
  let q : ℝ := kappa * Lmax
  have hkappa_nn : 0 ≤ kappa := add_nonneg (div_nonneg (sub_nonneg.mpr hα1) hB.le)
    (div_nonneg (Real.rpow_nonneg htf α) (mul_pos hB (Real.Gamma_pos_of_pos hα0)).le)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hcontr
  have hm0_nn : 0 ≤ m 0 := by
    obtain ⟨u0, hu0⟩ := hK_ne
    have h0_mem : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf⟩
    have hc := mem_cylinderSet_iff.mp (hsol_cyl ⟨u0, hu0⟩ 0 h0_mem)
    exact (mem_nonnegRegion_iff_forall.mp hc.1 0).trans (hc.2.2.2 0)
  have hm2_nn : 0 ≤ m 2 := by
    obtain ⟨u0, hu0⟩ := hK_ne
    have h0_mem : (0 : ℝ) ∈ Icc 0 tf := ⟨le_rfl, htf⟩
    have hc := mem_cylinderSet_iff.mp (hsol_cyl ⟨u0, hu0⟩ 0 h0_mem)
    exact (mem_nonnegRegion_iff_forall.mp hc.1 2).trans (hc.2.2.2 2)
  let L_J : ℝ := tf * (2 * (kappa * (2 * m 0 + 4 * m 2) / (1 - q)) + (|w 0| + |w 1| + |w 2|))
  have hLJ_nn : 0 ≤ L_J := by dsimp [L_J]; positivity
  have hJ_lip : LipschitzOnWith (Real.toNNReal L_J) Jof K := by
    refine LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    dsimp only [Jof]
    rw [dite_eq_left hu, dite_eq_left hv]
    have hXY := trajectory_diff_le_of_solutions hp hα0 hα1 hB htf hNh hNr
      (hK_box u hu) huMax (hsol_cyl ⟨u, hu⟩) (hsol_cyl ⟨v, hv⟩)
      (hsol_eq ⟨u, hu⟩) (hsol_eq ⟨v, hv⟩) hLmax hcontr
    have hJ := objectiveFunctional_sub_abs_le (w := w) (X := solOf ⟨u, hu⟩) (Y := solOf ⟨v, hv⟩)
      htf (hK_box u hu) (hK_box v hv)
    calc |objectiveFunctional tf w (TrajectorySpace.toStatePath tf (solOf ⟨u, hu⟩))
            (extendControl tf u) -
          objectiveFunctional tf w (TrajectorySpace.toStatePath tf (solOf ⟨v, hv⟩))
            (extendControl tf v)|
        ≤ tf * (2 * ‖solOf ⟨u, hu⟩ - solOf ⟨v, hv⟩‖ +
            (|w 0| + |w 1| + |w 2|) * ‖u - v‖) := hJ
      _ ≤ tf * (2 * ((kappa * (2 * m 0 + 4 * m 2) / (1 - q)) * ‖u - v‖) +
            (|w 0| + |w 1| + |w 2|) * ‖u - v‖) := by gcongr
      _ = L_J * ‖u - v‖ := by dsimp [L_J, kappa, q]; ring
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne hJ_lip.continuousOn
  refine ⟨uStar, huStar_mem, solOf ⟨uStar, huStar_mem⟩, hsol_ball ⟨uStar, huStar_mem⟩,
    hsol_eq ⟨uStar, huStar_mem⟩, hsol_cyl ⟨uStar, huStar_mem⟩, fun u hu X hX_ball hX_sol ↦ ?_⟩
  have hX_eq : X = solOf ⟨u, hu⟩ := hsol_uniq ⟨u, hu⟩ X hX_ball hX_sol
  rw [hX_eq]
  have hmin := (isMinOn_iff.mp huStar_min) u hu
  dsimp only [Jof] at hmin
  rw [dite_eq_left huStar_mem, dite_eq_left hu] at hmin
  exact hmin

private lemma rpow_half_le_three_opt {c : ℝ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) :
    c ^ (1 / 2 : ℝ) ≤ 3 := by
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (Real.rpow_le_rpow hc0 hc9 (by norm_num)).trans_eq h9

private lemma mul_coord_bounds_opt {a b A : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ A) (hb0 : 0 ≤ b)
    (hb : b ≤ 3 / 2) : 0 ≤ a * b ∧ a * b ≤ A * (3 / 2) :=
  ⟨mul_nonneg ha0 hb0, mul_le_mul ha hb hb0 (ha0.trans ha)⟩

private lemma one_le_gamma_one_half_opt : (1 : ℝ) ≤ Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)

private lemma section7Rates_rpow_bounds_opt :
    section7Rates.θh ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.θr ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.β1 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.β2 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.β3 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α1 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.α2 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α3 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.φ ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.τ ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.γ ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.μh ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.μr ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.δh ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.δr ^ (1 / 2 : ℝ) ≤ 3 := by
  have hp := section7Rates_isPositive
  exact ⟨rpow_half_le_three_opt hp.θh_pos.le (by rw [section7Rates_θh]; norm_num),
    rpow_half_le_three_opt hp.θr_pos.le (by rw [section7Rates_θr]; norm_num),
    rpow_half_le_three_opt hp.β1_pos.le (by rw [section7Rates_β1]; norm_num),
    rpow_half_le_three_opt hp.β2_pos.le (by rw [section7Rates_β2]),
    rpow_half_le_three_opt hp.β3_pos.le (by rw [section7Rates_β3]; norm_num),
    rpow_half_le_three_opt hp.α1_pos.le (by rw [section7Rates_α1]; norm_num),
    rpow_half_le_three_opt hp.α2_pos.le (by rw [section7Rates_α2]; norm_num),
    rpow_half_le_three_opt hp.α3_pos.le (by rw [section7Rates_α3]; norm_num),
    rpow_half_le_three_opt hp.φ_pos.le (by rw [section7Rates_φ]; norm_num),
    rpow_half_le_three_opt hp.τ_pos.le (by rw [section7Rates_τ]; norm_num),
    rpow_half_le_three_opt hp.γ_pos.le (by rw [section7Rates_γ]; norm_num),
    rpow_half_le_three_opt hp.μh_pos.le (by rw [section7Rates_μh]; norm_num),
    rpow_half_le_three_opt hp.μr_pos.le (by rw [section7Rates_μr]; norm_num),
    rpow_half_le_three_opt hp.δh_pos.le (by rw [section7Rates_δh]; norm_num),
    rpow_half_le_three_opt hp.δr_pos.le (by rw [section7Rates_δr]; norm_num)⟩

private lemma section7_coupledLipschitz_box_le (j : Fin 8) :
    coupledLipschitzConst section7Rates (1 / 2) (fun _ ↦ 3 / 2) 4 2 (fun _ ↦ 1) j ≤ 42 := by
  rcases section7Rates_rpow_bounds_opt with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hu0 : (fun _ : Fin 3 ↦ (1 : ℝ)) 0 = 1 := rfl
  have hu1 : (fun _ : Fin 3 ↦ (1 : ℝ)) 1 = 1 := rfl
  have hu2 : (fun _ : Fin 3 ↦ (1 : ℝ)) 2 = 1 := rfl
  revert j; refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [coupledLipschitzConst_def]; linarith)

private lemma section7_box_drift_abs_le {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, 0 ≤ u k ∧ u k ≤ 1)
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ CylinderSet (fun _ ↦ 3 / 2) 4 2) (i : Fin 8) :
    |controlledDrift section7Rates (1 / 2) u x i| ≤ 28 := by
  have hp := section7Rates_isPositive
  rcases section7Rates_rpow_bounds_opt with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  rcases mem_cylinderSet_iff.mp hx with ⟨hx_nn, hNh, hNr, hm⟩
  have h0 := mem_nonnegRegion_iff_forall.mp hx_nn
  have pβ1 := mul_coord_bounds_opt (hp.β1_rpow_pos _).le hβ1 (h0 7) (hm 7)
  have pβ2 := mul_coord_bounds_opt (hp.β2_rpow_pos _).le hβ2 (h0 2) (hm 2)
  have pβ3 := mul_coord_bounds_opt (hp.β3_rpow_pos _).le hβ3 (h0 7) (hm 7)
  have hΛh : 0 ≤ (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
      section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ∧
      (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
        section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ≤ 9 := by
    refine ⟨div_nonneg (mul_nonneg (by linarith only [pβ1.1, pβ2.1]) (h0 0))
      (by linarith only [hNh]), ?_⟩
    have hq : x 0 / totalHuman x ≤ 1 := (div_le_one (by linarith only [hNh])).mpr
      (by have c1 := h0 1; have c2 := h0 2; have c3 := h0 3; have c4 := h0 4
          rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]
          linarith only [c1, c2, c3, c4])
    rw [mul_div_assoc]
    exact (mul_le_mul (by linarith only [pβ1.2, pβ2.2] : _ ≤ (9 : ℝ)) hq
      (div_nonneg (h0 0) (by linarith only [hNh])) (by norm_num)).trans_eq (mul_one _)
  have hΛr : 0 ≤ section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ∧
      section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ≤ 9 / 2 := by
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (hp.β3_rpow_pos _).le (h0 5)) (h0 7))
      (by linarith only [hNr]), ?_⟩
    have hq : x 5 / totalRodent x ≤ 1 := (div_le_one (by linarith only [hNr])).mpr
      (by have c6 := h0 6; have c7 := h0 7
          rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; linarith only [c6, c7])
    rw [show section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x =
        (section7Rates.β3 ^ (1 / 2 : ℝ) * x 7) * (x 5 / totalRodent x) by ring]
    exact (mul_le_mul (by linarith only [pβ3.2] : _ ≤ (9 / 2 : ℝ)) hq
      (div_nonneg (h0 5) (by linarith only [hNr])) (by norm_num)).trans_eq (mul_one _)
  have hu0 := mul_coord_bounds_opt (hu 0).1 (hu 0).2 (h0 0) (hm 0)
  have hu1 := mul_coord_bounds_opt (hu 1).1 (hu 1).2 (h0 2) (hm 2)
  have hu2 := mul_coord_bounds_opt (hu 2).1 (hu 2).2 (h0 2) (hm 2)
  have hu0s := mul_coord_bounds_opt (hu 0).1 (hu 0).2 (h0 0) (hm 0)
  revert i; refine fin8_forall_opt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have a := mul_coord_bounds_opt (hp.μh_rpow_pos _).le hμh (h0 0) (hm 0)
    have b := mul_coord_bounds_opt (hp.φ_rpow_pos _).le hφ (h0 3) (hm 3)
    have c := hp.θh_rpow_pos (1 / 2)
    rw [← sh_apply, sh_controlledDrift, sh_apply, qh_apply, ih_apply, ir_apply, abs_le]
    constructor <;> linarith only [c, hθh, hΛh.1, hΛh.2, a.1, a.2, b.1, b.2, hu0.1, hu0.2]
  · have s0 : 0 ≤ section7Rates.α1 ^ (1 / 2 : ℝ) + section7Rates.α2 ^ (1 / 2 : ℝ) +
        section7Rates.μh ^ (1 / 2 : ℝ) := by
      have ha1 := (hp.α1_rpow_pos (1 / 2)).le; have ha2 := (hp.α2_rpow_pos (1 / 2)).le
      have hmh := (hp.μh_rpow_pos (1 / 2)).le; linarith only [ha1, ha2, hmh]
    have a := mul_coord_bounds_opt (A := 9) s0 (by linarith only [hα1, hα2, hμh]) (h0 1) (hm 1)
    rw [← eh_apply, eh_controlledDrift, sh_apply, eh_apply, ih_apply, ir_apply, abs_le]
    constructor <;> linarith only [hΛh.1, hΛh.2, a.1, a.2]
  · have a := mul_coord_bounds_opt (A := 3) (hp.α1_rpow_pos _).le hα1 (h0 1) (hm 1)
    have s0 : 0 ≤ section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) +
        section7Rates.γ ^ (1 / 2 : ℝ) := by
      have hmh := (hp.μh_rpow_pos (1 / 2)).le; have hdh := (hp.δh_rpow_pos (1 / 2)).le
      have hgm := (hp.γ_rpow_pos (1 / 2)).le; linarith only [hmh, hdh, hgm]
    have b := mul_coord_bounds_opt (A := 9) s0 (by linarith only [hμh, hδh, hγ]) (h0 2) (hm 2)
    rw [← ih_apply, ih_controlledDrift, eh_apply, ih_apply, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, hu1.1, hu1.2, hu2.1, hu2.2]
  · have a := mul_coord_bounds_opt (A := 3) (hp.α2_rpow_pos _).le hα2 (h0 1) (hm 1)
    have s0 : 0 ≤ section7Rates.φ ^ (1 / 2 : ℝ) + section7Rates.τ ^ (1 / 2 : ℝ) +
        section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.φ_rpow_pos (1 / 2)).le; have hp2 := (hp.τ_rpow_pos (1 / 2)).le
      have hp3 := (hp.μh_rpow_pos (1 / 2)).le; have hp4 := (hp.δh_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2, hp3, hp4]
    have b := mul_coord_bounds_opt (A := 12) s0 (by linarith only [hφ, hτ, hμh, hδh]) (h0 3) (hm 3)
    rw [← qh_apply, qh_controlledDrift, eh_apply, qh_apply, ih_apply, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, hu2.1, hu2.2]
  · have a := mul_coord_bounds_opt (A := 3) (hp.γ_rpow_pos _).le hγ (h0 2) (hm 2)
    have b := mul_coord_bounds_opt (A := 3) (hp.τ_rpow_pos _).le hτ (h0 3) (hm 3)
    have c := mul_coord_bounds_opt (A := 3) (hp.μh_rpow_pos _).le hμh (h0 4) (hm 4)
    rw [← rh_apply, rh_controlledDrift, sh_apply, ih_apply, qh_apply, rh_apply, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, hu0s.1, hu0s.2, hu1.1, hu1.2]
  · have a := mul_coord_bounds_opt (A := 3) (hp.μr_rpow_pos _).le hμr (h0 5) (hm 5)
    have c := hp.θr_rpow_pos (1 / 2)
    rw [← sr_apply, sr_controlledDrift, sr_apply, ir_apply, abs_le]
    constructor <;> linarith only [c, hθr, hΛr.1, hΛr.2, a.1, a.2]
  · have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.α3 ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.μr_rpow_pos (1 / 2)).le; have hp2 := (hp.α3_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2]
    have a := mul_coord_bounds_opt (A := 6) s0 (by linarith only [hμr, hα3]) (h0 6) (hm 6)
    rw [← er_apply, er_controlledDrift, sr_apply, er_apply, ir_apply, abs_le]
    constructor <;> linarith only [hΛr.1, hΛr.2, a.1, a.2]
  · have a := mul_coord_bounds_opt (A := 3) (hp.α3_rpow_pos _).le hα3 (h0 6) (hm 6)
    have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.δr ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.μr_rpow_pos (1 / 2)).le; have hp2 := (hp.δr_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2]
    have b := mul_coord_bounds_opt (A := 6) s0 (by linarith only [hμr, hδr]) (h0 7) (hm 7)
    rw [← ir_apply, ir_controlledDrift, er_apply, ir_apply, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- Joint non-vacuity sanity verification for `exists_optimal_control_of_compact_controls` on
`section7Rates` over `lipschitzControlCompactSet 1 Lu` at $\alpha = 1/2$, $B = 1000$, $t_f = 1$,
and $x_0 = (1, \dots, 1)$. -/
theorem exists_optimal_control_section7_lipschitz (Lu : ℝ) (hLu : 0 ≤ Lu) (w : Fin 3 → ℝ) :
    let x₀ := mkCompartments 1 1 1 1 1 1 1 1
    let m : Fin 8 → ℝ := fun _ ↦ 3 / 2
    ∃ uStar ∈ lipschitzControlCompactSet 1 Lu,
      ∃ Xstar ∈ Metric.closedBall (TrajectorySpace.const 1 x₀) (1 / 2),
        IsControlledABVolterraSolution section7Rates (1 / 2) 1000 1
          (extendControl 1 uStar) x₀ (TrajectorySpace.toStatePath 1 Xstar) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          TrajectorySpace.toStatePath 1 Xstar t ∈ CylinderSet m 4 2) ∧
        ∀ u ∈ lipschitzControlCompactSet 1 Lu,
          ∀ X ∈ Metric.closedBall (TrajectorySpace.const 1 x₀) (1 / 2),
          IsControlledABVolterraSolution section7Rates (1 / 2) 1000 1
            (extendControl 1 u) x₀ (TrajectorySpace.toStatePath 1 X) →
          objectiveFunctional 1 w (TrajectorySpace.toStatePath 1 Xstar) (extendControl 1 uStar) ≤
            objectiveFunctional 1 w (TrajectorySpace.toStatePath 1 X) (extendControl 1 u) := by
  intro x₀ m
  have hx₀_eq : ∀ i : Fin 8, x₀ i = 1 :=
    fin8_forall_opt (by rw [← sh_apply]; simp [x₀]) (by rw [← eh_apply]; simp [x₀])
      (by rw [← ih_apply]; simp [x₀]) (by rw [← qh_apply]; simp [x₀])
      (by rw [← rh_apply]; simp [x₀]) (by rw [← sr_apply]; simp [x₀])
      (by rw [← er_apply]; simp [x₀]) (by rw [← ir_apply]; simp [x₀])
  have hball : ∀ X ∈ Metric.closedBall (TrajectorySpace.const 1 x₀) (1 / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, TrajectorySpace.toStatePath 1 X t ∈ CylinderSet m 4 2 :=
    fun X hX t ht ↦ closedBall_const_subset_cylinderSet
      (fun i ↦ by rw [hx₀_eq i]; norm_num)
      (by simp only [x₀, totalHuman_mkCompartments]; norm_num)
      (by simp only [x₀, totalRodent_mkCompartments]; norm_num)
      (fun i ↦ by rw [hx₀_eq i]; dsimp only [m]; norm_num) hX ht
  have hp_pos := section7Rates_isPositive
  have hK_le : (1 - (1 / 2 : ℝ)) / 1000 + (1 : ℝ) ^ (1 / 2 : ℝ) / (1000 * Real.Gamma (1 / 2)) ≤
      3 / 2000 := by
    rw [Real.one_rpow]
    have hd : (1 : ℝ) / (1000 * Real.Gamma (1 / 2)) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [one_le_gamma_one_half_opt])
    linarith
  have hsum28 : (∑ _ : Fin 8, (28 : ℝ)) = 224 := by norm_num
  refine exists_optimal_control_of_compact_controls (B := 1000) (gMax := fun _ ↦ 28) (Lmax := 42)
    (uMax := fun _ ↦ 1) hp_pos.isNonneg (by norm_num) (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (by norm_num) (by norm_num)
    (isCompact_lipschitzControlCompactSet 1 Lu hLu)
    ⟨0, zero_mem_lipschitzControlCompactSet hLu⟩
    (fun u hu ↦ hu.1) (fun _ ↦ by norm_num) hball (fun _ ↦ by norm_num)
    (fun u hu t ht x hx i ↦ ?_) (by rw [hsum28]; linarith only [hK_le])
    (by norm_num) section7_coupledLipschitz_box_le (by linarith only [hK_le])
  refine section7_box_drift_abs_le (fun k ↦ ?_) hx i
  rw [extendControl_apply_mem u ht]
  have hmem := mem_controlBox_iff.mp (hu.1 ⟨t, ht⟩) k
  exact ⟨hmem.1, hmem.2.trans (by norm_num)⟩

/-! ### Part 3: Counterexample to Unconditional `\cite{Lukes,Fleming}` Applicability -/

/-- Counterexample showing that Lipschitz RHS plus all eight uncoupled diagonal partial Lipschitz
contraction conditions does **not** ensure well-posedness of the optimal-control state map or
cost functional: on positive parameters `diagonalCounterexampleRates`, the identical admissible
zero control $u \equiv 0$ admits two distinct nonnegative `CylinderSet`-valued AB-Volterra state
trajectories $X_1, X_2$ starting from the same initial state $x_0$ with strictly distinct costs
$0 = J(X_1, 0) < J(X_2, 0)$ for every control weight vector $w$. -/
theorem lukes_fleming_nonuniqueness_cost_counterexample (w : Fin 3 → ℝ) :
    let p := diagonalCounterexampleRates
    let α : ℝ := 1 / 2
    let B : ℝ := 1
    let M₀ : ℝ := 1 / (2 : ℝ) ^ 60
    let x₀ := mkCompartments (p.θh ^ α / p.μh ^ α) 0 0 0 0 (p.θr ^ α / p.μr ^ α) 0 0
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    p.IsPositive ∧ 0 < α ∧ α < 1 ∧ 0 < B ∧ 0 < M₀ ∧
      (0 : ℝ → Fin 3 → ℝ) ∈ admissibleControls M₀ ∧
      (∀ i : Fin 8,
        ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) *
          partialLipschitzConst p α m (1 / 2) (1 / 2) 0 i < 1) ∧
      ∃ X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₁ ∧
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₂ ∧
        X₁ 0 ≠ X₂ 0 ∧
        (∀ t ∈ Icc 0 M₀, X₁ t ∈ nonnegRegion ∧ X₂ t ∈ nonnegRegion) ∧
        objectiveFunctional M₀ w X₁ 0 = 0 ∧
        0 < objectiveFunctional M₀ w X₂ 0 := by
  intro p α B M₀ x₀ m
  obtain ⟨hp_pos, hα0, hα1, hB, hM₀, hdiag, X₁, X₂, h1, h2, hne, hcyl, h1_inf, h2_inf⟩ :=
    nonunique_volterra_positive_infected_companion
  refine ⟨hp_pos, hα0, hα1, hB, hM₀, zero_mem_admissibleControls M₀, hdiag, X₁, X₂, h1, h2, hne,
    fun t ht ↦ ⟨(mem_cylinderSet_iff.mp (hcyl t ht).1).1,
      (mem_cylinderSet_iff.mp (hcyl t ht).2).1⟩, ?_, ?_⟩
  · rw [objectiveFunctional_apply]
    have hz : ∀ t ∈ Icc (0 : ℝ) M₀, controlLagrangian w (X₁ t) 0 = 0 := fun t ht ↦ by
      simp [controlLagrangian_apply, (h1_inf t ht).1, (h1_inf t ht).2]
    rw [intervalIntegral.integral_congr fun t ht ↦ ?_]
    · exact intervalIntegral.integral_zero
    · exact hz t ((Set.uIcc_of_le hM₀.le).subset ht)
  · rw [objectiveFunctional_apply]
    have hcont : ContinuousOn (fun t ↦ controlLagrangian w (X₂ t) 0) (Icc 0 M₀) := by
      have hX₂_cont := (isControlledABVolterraSolution_iff.mp h2).1
      have hc : ContinuousOn (fun t ↦ ihCLM (X₂ t) + ehCLM (X₂ t)) (Icc 0 M₀) :=
        (ihCLM.continuous.comp_continuousOn hX₂_cont).add
          (ehCLM.continuous.comp_continuousOn hX₂_cont)
      exact hc.congr fun t _ ↦ by
        simp [controlLagrangian_apply, ihCLM_apply, ehCLM_apply]
    refine intervalIntegral.integral_pos hM₀ hcont (fun t ht ↦ ?_)
      ⟨0, left_mem_Icc.mpr hM₀.le, ?_⟩
    · have hb := h2_inf t (Set.Ioc_subset_Icc_self ht)
      simp only [controlLagrangian_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith [hb.1, hb.2]
    · have hb := h2_inf 0 (left_mem_Icc.mpr hM₀.le)
      simp only [controlLagrangian_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith [hb.1, hb.2]

end Papers.arxiv_2602_13208
