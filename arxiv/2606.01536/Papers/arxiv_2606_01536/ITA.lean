module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors to Solve
   Monotone Inclusions", arXiv:2606.01536, https://arxiv.org/abs/2606.01536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01536.Preliminaries

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Convergence of the Inexact Tseng Algorithm (ITA)

This module formalizes Section 4 of `Inexact_PPA.tex`:

1. **`Papers.arxiv_2606_01536.tsengOp`, `tsengOp_def`, `tsengOp_apply`**: the regularized
   Tseng forward-backward-forward operator
   $T(x) = J_{\gamma \widetilde{A}}(x - \gamma B x) + \gamma(B x - B(J_{\gamma \widetilde{A}}(x -
   \gamma B x)))$ with $\widetilde{A} = A + \varepsilon I$.
2. **`Papers.arxiv_2606_01536.IsITASequence`, `Papers.arxiv_2606_01536.IsITASequenceWithError`
   **: both the explicit resolvent-error formulation
   $(y_k = J_{\gamma \widetilde{A}}(x_k - \gamma B x_k) + z_k$,
   $x_{k+1} = y_k + \gamma(B x_k - B y_k))$ and the rewritten bounded-perturbation iteration
   $x_{k+1} = T x_k + t_{k+1}$ with $\|t_{k+1}\| \le \delta$, plus the bridge
   `isITASequenceWithError_of_isITASequence` showing $\|t_{k+1}\| \le (1 + \gamma L)\|z_k\|$.
3. **Fixed-point correspondence & repaired Lemma `\label{ab}`**:
   - `isMaximalMonotone_tikhonovAdd`: maximal monotonicity of $\widetilde{A} + B$.
   - `isFixedPt_tsengOp_iff_mem_zeroSet`: fixed points of $T$ coincide with $\mathrm{zer}(A +
     B + \varepsilon I)$, giving unique fixed point `tikhonovSumZero A B ε`.
   - `norm_tsengOp_sub_le`: repaired star-contraction inequality
     $\|T x - x^*\| \le \sqrt{1 - \gamma\varepsilon}\|x - x^*\|$ under $\gamma > 0$ and
     $\gamma^2 L^2 \le 1 - 2\gamma\varepsilon$.
4. **Repaired Theorem `\label{thm:ita}`**:
   - `ita_limsup_infDist_le`: quantitative bound
     $\limsup_{k \to \infty} d(x_k, S) \le \delta(1 + 2\gamma^{-1}\varepsilon^{-1}) +
     \rho(\varepsilon a)$ under $\varepsilon a \le \sigma$ (where $S = \mathrm{zer}(A + B)$ and
     $a = \|P_S(0)\|$).
   - `ita_limsup_infDist_le_of_globallyRContinuous`: global-$R$-continuity fixed-$\varepsilon$
     corollary.
   - `ita_tendsto_zero_of_delta_sq`: choosing $\delta = \varepsilon^2$,
     $\limsup_{k \to \infty} d(x_\varepsilon(k), S) \to 0$ as $\varepsilon \to 0^+$.
5. **Non-vacuity witness** (`exists_ita_witness_euclideanFin2`): joint satisfiability of all
   hypotheses of `ita_limsup_infDist_le` on `EuclideanSpace ℝ (Fin 2)` with `a = 1 ≠ 0` and
   nonsummable constant-norm errors.

## Main declarations

- `Papers.arxiv_2606_01536.tsengOp`, `tsengOp_def`, `tsengOp_apply`
- `Papers.arxiv_2606_01536.IsITASequence`, `isITASequence_def`, `isITASequence_iff`
- `Papers.arxiv_2606_01536.IsITASequenceWithError`, `isITASequenceWithError_def`,
  `isITASequenceWithError_iff`, `isITASequenceWithError_of_isITASequence`
- `Papers.arxiv_2606_01536.isMaximalMonotone_tikhonovAdd`,
  `Papers.arxiv_2606_01536.tikhonovSumZero`, `tikhonovSumZero_def`,
  `Papers.arxiv_2606_01536.tikhonovSumZero_mem_zeroSet`,
  `Papers.arxiv_2606_01536.eq_tikhonovSumZero_of_mem_zeroSet`,
  `Papers.arxiv_2606_01536.mem_zeroSet_of_isFixedPt_tsengOp`,
  `Papers.arxiv_2606_01536.isFixedPt_tsengOp_of_mem_zeroSet`,
  `Papers.arxiv_2606_01536.isFixedPt_tsengOp_iff`
- `Papers.arxiv_2606_01536.norm_tsengOp_sub_le`
- `Papers.arxiv_2606_01536.ita_limsup_infDist_le`
- `Papers.arxiv_2606_01536.ita_limsup_infDist_le_of_globallyRContinuous`
- `Papers.arxiv_2606_01536.ita_tendsto_zero_of_delta_sq`
- `Papers.arxiv_2606_01536.exists_ita_witness_euclideanFin2`

## Source correspondence

Anchored to `Inexact_PPA.tex` (`arXiv:2606.01536`):
- Section 4: equations `\eqref{sum}`, `\eqref{tseng1}`, `\eqref{det}`, ITA rewriting
  (lines 611–635), Lemma `\label{ab}` (lines 639–644), Theorem `\label{thm:ita}` (lines 692–720).

## Formalization Notes

1. Lemma `\label{ab}` asserts global $\kappa$-Lipschitz continuity of $x \mapsto \|T x - x^*\|$
   rather than the star-contraction $\|T x - x^*\| \le \kappa \|x - x^*\|$ proved in lines
   646–688 (repaired in `norm_tsengOp_sub_le`; see `README.md#formalization-notes` and
   `Papers.arxiv_2606_01536.erratum_lemma_ab_not_lipschitz`).
2. Theorem `\label{thm:ita}` omits `\limsup_{k \to \infty}` on $d(x_k, S)$ and omits the radius
   constraint $\varepsilon a \le \sigma$ (repaired in `ita_limsup_infDist_le`; see
   `README.md#formalization-notes`
   and `Papers.arxiv_2606_01536.erratum_thm_ita_no_limsup_counterexample`,
   `Papers.arxiv_2606_01536.erratum_thm_ita_fixed_eps_counterexample`).
-/

@[expose] public section

open Filter PaperLib Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_01536

section ITADefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The regularized Tseng forward-backward-forward operator
`T x = y + γ • (B x - B y)` where `y = resolvent (tikhonovOp A ε) γ (x - γ • B x)`. -/
noncomputable def tsengOp (A : H → Set H) (B : H → H) (γ ε : ℝ) (x : H) : H :=
  let y := MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x)
  y + γ • (B x - B y)

/-- Definitional unfolding of `Papers.arxiv_2606_01536.tsengOp`. -/
theorem tsengOp_def (A : H → Set H) (B : H → H) (γ ε : ℝ) (x : H) :
    tsengOp A B γ ε x =
      MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x) +
        γ • (B x - B (MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x))) := rfl

/-- Evaluation formula for `Papers.arxiv_2606_01536.tsengOp`. -/
@[simp, grind =]
theorem tsengOp_apply (A : H → Set H) (B : H → H) (γ ε : ℝ) (x : H) :
    tsengOp A B γ ε x =
      MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x) +
        γ • (B x - B (MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x))) := rfl

/-- Explicit two-step Inexact Tseng Algorithm (ITA) sequence with resolvent errors `z`:
`y k = resolvent (tikhonovOp A ε) γ (x k - γ • B (x k)) + z k` and
`x (k + 1) = y k + γ • (B (x k) - B (y k))`. -/
def IsITASequence (A : H → Set H) (B : H → H) (γ ε : ℝ) (x y z : ℕ → H) : Prop :=
  (∀ k : ℕ, y k = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k)) + z k) ∧
    ∀ k : ℕ, x (k + 1) = y k + γ • (B (x k) - B (y k))

/-- Definitional unfolding of `Papers.arxiv_2606_01536.IsITASequence`. -/
theorem isITASequence_def (A : H → Set H) (B : H → H) (γ ε : ℝ) (x y z : ℕ → H) :
    IsITASequence A B γ ε x y z =
      ((∀ k : ℕ, y k = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k)) + z k) ∧
        ∀ k : ℕ, x (k + 1) = y k + γ • (B (x k) - B (y k))) := rfl

/-- Characterization of `Papers.arxiv_2606_01536.IsITASequence`. -/
@[simp, grind =]
theorem isITASequence_iff {A : H → Set H} {B : H → H} {γ ε : ℝ} {x y z : ℕ → H} :
    IsITASequence A B γ ε x y z ↔
      (∀ k : ℕ, y k = MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k)) + z k) ∧
        ∀ k : ℕ, x (k + 1) = y k + γ • (B (x k) - B (y k)) :=
  Iff.rfl

/-- Rewritten Inexact Tseng Algorithm iteration `x (k + 1) = tsengOp A B γ ε (x k) + t (k + 1)`
with bounded nonsummable perturbations `‖t (k + 1)‖ ≤ δ`. -/
def IsITASequenceWithError (A : H → Set H) (B : H → H) (γ ε δ : ℝ) (x t : ℕ → H) : Prop :=
  (∀ k : ℕ, x (k + 1) = tsengOp A B γ ε (x k) + t (k + 1)) ∧
    ∀ k : ℕ, ‖t (k + 1)‖ ≤ δ

/-- Definitional unfolding of `Papers.arxiv_2606_01536.IsITASequenceWithError`. -/
theorem isITASequenceWithError_def (A : H → Set H) (B : H → H) (γ ε δ : ℝ) (x t : ℕ → H) :
    IsITASequenceWithError A B γ ε δ x t =
      ((∀ k : ℕ, x (k + 1) = tsengOp A B γ ε (x k) + t (k + 1)) ∧
        ∀ k : ℕ, ‖t (k + 1)‖ ≤ δ) := rfl

/-- Characterization of `Papers.arxiv_2606_01536.IsITASequenceWithError`. -/
@[simp, grind =]
theorem isITASequenceWithError_iff {A : H → Set H} {B : H → H} {γ ε δ : ℝ} {x t : ℕ → H} :
    IsITASequenceWithError A B γ ε δ x t ↔
      (∀ k : ℕ, x (k + 1) = tsengOp A B γ ε (x k) + t (k + 1)) ∧
        ∀ k : ℕ, ‖t (k + 1)‖ ≤ δ :=
  Iff.rfl

/-- Rewriting bridge (Section 4, lines 618–628): an explicit ITA sequence `(x, y, z)` with
`L`-Lipschitz `B` and `‖z k‖ ≤ δ₀` satisfies `IsITASequenceWithError` with tolerance
`δ = (1 + γ * L) * δ₀`. -/
theorem isITASequenceWithError_of_isITASequence {A : H → Set H} {B : H → H} {L : ℝ≥0}
    (hB_lip : LipschitzWith L B) {γ ε δ₀ : ℝ} (hγ : 0 ≤ γ)
    {x y z : ℕ → H} (hita : IsITASequence A B γ ε x y z) (hz : ∀ k : ℕ, ‖z k‖ ≤ δ₀) :
    let t : ℕ → H := fun k ↦ match k with
      | 0 => 0
      | k + 1 => z k + γ • (B (MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k))) -
          B (y k))
    IsITASequenceWithError A B γ ε ((1 + γ * (L : ℝ)) * δ₀) x t := by
  intro t
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · let w := MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k))
    have hyk : y k = w + z k := hita.1 k
    have hxk1 : x (k + 1) = y k + γ • (B (x k) - B (y k)) := hita.2 k
    dsimp only [t, tsengOp_apply]
    change x (k + 1) = (w + γ • (B (x k) - B w)) + (z k + γ • (B w - B (y k)))
    rw [hxk1, hyk, smul_sub, smul_sub, smul_sub]
    abel
  · let w := MonotoneOperator.resolvent (tikhonovOp A ε) γ (x k - γ • B (x k))
    have hyk : y k = w + z k := hita.1 k
    have hlip : ‖B w - B (y k)‖ ≤ (L : ℝ) * ‖w - y k‖ := by
      simpa [dist_eq_norm] using hB_lip.dist_le_mul w (y k)
    have hwy : w - y k = -z k := by rw [hyk]; abel
    rw [hwy, norm_neg] at hlip
    dsimp only [t]
    calc ‖z k + γ • (B w - B (y k))‖
        ≤ ‖z k‖ + ‖γ • (B w - B (y k))‖ := norm_add_le _ _
      _ = ‖z k‖ + γ * ‖B w - B (y k)‖ := by rw [norm_smul, Real.norm_of_nonneg hγ]
      _ ≤ ‖z k‖ + γ * ((L : ℝ) * ‖z k‖) := by gcongr
      _ = (1 + γ * (L : ℝ)) * ‖z k‖ := by ring
      _ ≤ (1 + γ * (L : ℝ)) * δ₀ :=
          mul_le_mul_of_nonneg_left (hz k) (add_nonneg zero_le_one (mul_nonneg hγ L.coe_nonneg))

end ITADefs

section TsengFixedPoint

section TsengDefsNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma opAdd_tikhonov_eq {A : H → Set H} (B : H → H) (ε : ℝ) :
    MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B) =
      tikhonovOp (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) ε := by
  funext x; ext w
  simp only [MonotoneOperator.mem_opAdd_iff, mem_tikhonovOp_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, rfl, rfl⟩
    exact ⟨u + B x, ⟨u, hu, B x, rfl, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    exact ⟨u + ε • x, ⟨u, hu, rfl⟩, B x, rfl, by abel⟩

/-- The unique zero $x^*$ of $\widetilde{A} + B = (A + B) + \varepsilon I$ for $\varepsilon > 0$. -/
noncomputable def tikhonovSumZero (A : H → Set H) (B : H → H) (ε : ℝ) : H :=
  tikhonovZero (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) ε

/-- Definitional unfolding of `Papers.arxiv_2606_01536.tikhonovSumZero`. -/
theorem tikhonovSumZero_def (A : H → Set H) (B : H → H) (ε : ℝ) :
    tikhonovSumZero A B ε =
      tikhonovZero (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) ε := rfl

end TsengDefsNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Maximal monotonicity of `(A + ε I) + B` when `A` is maximally monotone, `B` is monotone and
Lipschitz, and `0 ≤ ε`. -/
theorem isMaximalMonotone_tikhonovAdd {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B) {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B)) :=
  (isMaximalMonotone_tikhonovOp hA hε).add_ofFun_of_lipschitzWith hB_mono hB_lip

/-- For maximally monotone `A`, Lipschitz monotone `B`, and `0 < ε`, `tikhonovSumZero A B ε`
satisfies `0 ∈ (tikhonovOp A ε + ofFun B) xstar`. -/
theorem tikhonovSumZero_mem_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B) {ε : ℝ} (hε : 0 < ε) :
    tikhonovSumZero A B ε ∈
      MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B)) := by
  rw [opAdd_tikhonov_eq B ε, tikhonovSumZero_def]
  exact tikhonovZero_mem_zeroSet (hA.add_ofFun_of_lipschitzWith hB_mono hB_lip) hε

/-- Any zero of `tikhonovOp A ε + ofFun B` equals `tikhonovSumZero A B ε`. -/
theorem eq_tikhonovSumZero_of_mem_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B) {ε : ℝ} (hε : 0 < ε) {x : H}
    (hx : x ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B))) :
    x = tikhonovSumZero A B ε := by
  rw [opAdd_tikhonov_eq B ε] at hx
  exact eq_tikhonovZero_of_mem_zeroSet (hA.add_ofFun_of_lipschitzWith hB_mono hB_lip) hε hx

/-- Every fixed point of `tsengOp A B γ ε` with `0 < γ`, `0 ≤ ε`, and `γ * L < 1` is a zero of
`tikhonovOp A ε + ofFun B`. -/
theorem mem_zeroSet_of_isFixedPt_tsengOp {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_lip : LipschitzWith L B)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hγL : γ * (L : ℝ) < 1) {x : H}
    (hfix : tsengOp A B γ ε x = x) :
    x ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B)) := by
  let y := MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x)
  have hxy : x - y = γ • (B x - B y) := by
    have hfix' : y + γ • (B x - B y) = x := hfix
    calc x - y = (y + γ • (B x - B y)) - y := by rw [hfix']
      _ = γ • (B x - B y) := by abel
  have hnorm : ‖x - y‖ ≤ (γ * (L : ℝ)) * ‖x - y‖ := by
    calc ‖x - y‖ = ‖γ • (B x - B y)‖ := by rw [hxy]
      _ = γ * ‖B x - B y‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ γ * ((L : ℝ) * ‖x - y‖) := by
          gcongr
          simpa [dist_eq_norm] using hB_lip.dist_le_mul x y
      _ = (γ * (L : ℝ)) * ‖x - y‖ := by ring
  have hy_eq : y = x := by
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hle1 : 1 ≤ γ * (L : ℝ) := by nlinarith
    linarith
  have hmemA : γ⁻¹ • ((x - γ • B x) - y) ∈ tikhonovOp A ε y :=
    (isMaximalMonotone_tikhonovOp hA hε).sub_resolvent_mem hγ (x - γ • B x)
  rw [hy_eq] at hmemA
  have hneg : γ⁻¹ • ((x - γ • B x) - x) = -(B x) := by
    rw [show (x - γ • B x) - x = -(γ • B x) by abel, smul_neg, inv_smul_smul₀ hγ.ne']
  rw [hneg] at hmemA
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  exact ⟨-(B x), hmemA, B x, rfl, neg_add_cancel _⟩

/-- Every zero of `tikhonovOp A ε + ofFun B` is a fixed point of `tsengOp A B γ ε`
for `0 < γ`, `0 ≤ ε`. -/
theorem isFixedPt_tsengOp_of_mem_zeroSet {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) {x : H}
    (hx : x ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (tikhonovOp A ε) (MonotoneOperator.ofFun B))) :
    tsengOp A B γ ε x = x := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hx
  rcases hx with ⟨u, hu, _, rfl, h0⟩
  have hueq : u = -(B x) := eq_neg_of_add_eq_zero_left h0
  subst hueq
  have hy : MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x) = x := by
    symm
    rw [(isMaximalMonotone_tikhonovOp hA hε).eq_resolvent_iff_mem hγ]
    have hrew : γ⁻¹ • ((x - γ • B x) - x) = -(B x) := by
      rw [show (x - γ • B x) - x = -(γ • B x) by abel, smul_neg, inv_smul_smul₀ hγ.ne']
    rwa [hrew]
  dsimp only [tsengOp_apply]
  rw [hy, sub_self, smul_zero, add_zero]

/-- Fixed-point characterization of `tsengOp A B γ ε` under `γ > 0`, `ε > 0`, `γ * L < 1`. -/
theorem isFixedPt_tsengOp_iff {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hγL : γ * (L : ℝ) < 1)
    {x : H} :
    tsengOp A B γ ε x = x ↔ x = tikhonovSumZero A B ε := by
  constructor
  · intro hfix
    exact eq_tikhonovSumZero_of_mem_zeroSet hA hB_mono hB_lip hε
      (mem_zeroSet_of_isFixedPt_tsengOp hA hB_lip hγ hε.le hγL hfix)
  · rintro rfl
    exact isFixedPt_tsengOp_of_mem_zeroSet hA hγ hε.le
      (tikhonovSumZero_mem_zeroSet hA hB_mono hB_lip hε)

/-- **Repaired Lemma `\label{ab}` (Star-contraction of the regularized Tseng operator)**:
if `A` is maximally monotone, `B` is monotone and `L`-Lipschitz, `γ > 0`, `ε > 0`, and
`(γ * L) ^ 2 ≤ 1 - 2 * γ * ε`, then for `xstar = tikhonovSumZero A B ε` (the unique fixed point
of `T`) and all `x : H`,
`‖tsengOp A B γ ε x - xstar‖ ≤ Real.sqrt (1 - γ * ε) * ‖x - xstar‖` with
`Real.sqrt (1 - γ * ε) < 1`. -/
theorem norm_tsengOp_sub_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε) (x : H) :
    ‖tsengOp A B γ ε x - tikhonovSumZero A B ε‖ ≤
        Real.sqrt (1 - γ * ε) * ‖x - tikhonovSumZero A B ε‖ ∧
      0 ≤ 1 - γ * ε ∧ Real.sqrt (1 - γ * ε) < 1 := by
  let xstar : H := tikhonovSumZero A B ε
  let y : H := MonotoneOperator.resolvent (tikhonovOp A ε) γ (x - γ • B x)
  let Tx : H := tsengOp A B γ ε x
  have hge_sq : 0 ≤ 1 - 2 * γ * ε := (sq_nonneg _).trans hstep
  have hge1 : 0 ≤ 1 - γ * ε := by linarith [mul_pos hγ hε]
  have hlt1 : 1 - γ * ε < 1 := by linarith [mul_pos hγ hε]
  have hsqrt_lt : Real.sqrt (1 - γ * ε) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [mul_pos hγ hε]
  have hy_mem : γ⁻¹ • ((x - γ • B x) - y) ∈ tikhonovOp A ε y :=
    (isMaximalMonotone_tikhonovOp hA hε.le).sub_resolvent_mem hγ (x - γ • B x)
  have hxstar_mem : -(B xstar) ∈ tikhonovOp A ε xstar := by
    have hmem := tikhonovSumZero_mem_zeroSet hA hB_mono hB_lip hε
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at hmem
    rcases hmem with ⟨u, hu, _, rfl, h0⟩
    exact (eq_neg_of_add_eq_zero_left h0) ▸ hu
  have hstrong := isSetStronglyMonotone_tikhonovOp hA.isSetMonotone ε hy_mem hxstar_mem
  have hdiff_u : γ⁻¹ • ((x - γ • B x) - y) - -(B xstar) =
      -(γ⁻¹ • (y - x) + (B x - B xstar)) := by
    rw [show (x - γ • B x) - y = -(y - x) - γ • B x by abel, smul_sub, smul_neg,
      inv_smul_smul₀ hγ.ne']
    abel
  rw [hdiff_u, inner_neg_right] at hstrong
  have hle_neg : ⟪y - xstar, γ⁻¹ • (y - x) + (B x - B xstar)⟫_ℝ ≤ -(ε * ‖y - xstar‖ ^ 2) := by
    linarith
  have hB_mono_y : 0 ≤ ⟪y - xstar, B y - B xstar⟫_ℝ := by
    rw [real_inner_comm]
    exact hB_mono y xstar
  have hle_eq0 : ⟪y - xstar, γ⁻¹ • (y - x) + (B x - B y)⟫_ℝ ≤ -(ε * ‖y - xstar‖ ^ 2) := by
    have hsplit : γ⁻¹ • (y - x) + (B x - B xstar) =
        (γ⁻¹ • (y - x) + (B x - B y)) + (B y - B xstar) := by abel
    rw [hsplit, inner_add_right] at hle_neg
    linarith
  have hmul_gamma : ⟪Tx - x, y - xstar⟫_ℝ ≤ -(γ * ε * ‖y - xstar‖ ^ 2) := by
    have hTx : Tx - x = γ • (γ⁻¹ • (y - x) + (B x - B y)) := by
      dsimp only [Tx, tsengOp_apply, y]
      rw [smul_add, smul_inv_smul₀ hγ.ne']
      abel
    rw [hTx, real_inner_smul_left, real_inner_comm]
    have hmul := mul_le_mul_of_nonneg_left hle_eq0 hγ.le
    linarith
  have hinner_split : ⟪Tx - xstar, y - xstar⟫_ℝ ≤
      ⟪x - xstar, y - xstar⟫_ℝ - γ * ε * ‖y - xstar‖ ^ 2 := by
    have hadd : Tx - xstar = (Tx - x) + (x - xstar) := by abel
    rw [hadd, inner_add_left]
    linarith
  have hid_L : 2 * ⟪Tx - xstar, y - xstar⟫_ℝ =
      ‖Tx - xstar‖ ^ 2 + ‖y - xstar‖ ^ 2 - ‖Tx - y‖ ^ 2 := by
    have h := norm_sub_sq_real (Tx - xstar) (y - xstar)
    rw [show (Tx - xstar) - (y - xstar) = Tx - y by abel] at h
    linarith
  have hid_R : 2 * ⟪x - xstar, y - xstar⟫_ℝ =
      ‖x - xstar‖ ^ 2 + ‖y - xstar‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have h := norm_sub_sq_real (x - xstar) (y - xstar)
    rw [show (x - xstar) - (y - xstar) = x - y by abel] at h
    linarith
  have hTxy : ‖Tx - y‖ ≤ (γ * (L : ℝ)) * ‖x - y‖ := by
    have heq : Tx - y = γ • (B x - B y) := by
      dsimp only [Tx, tsengOp_apply, y]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg hγ.le]
    have hlip : ‖B x - B y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hB_lip.dist_le_mul x y
    calc γ * ‖B x - B y‖ ≤ γ * ((L : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left hlip hγ.le
      _ = (γ * (L : ℝ)) * ‖x - y‖ := by ring
  have hTxy_sq : ‖Tx - y‖ ^ 2 ≤ (1 - 2 * γ * ε) * ‖x - y‖ ^ 2 := by
    have hsq1 : ‖Tx - y‖ ^ 2 ≤ ((γ * (L : ℝ)) * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hTxy 2
    have hsq2 : ((γ * (L : ℝ)) * ‖x - y‖) ^ 2 = (γ * (L : ℝ)) ^ 2 * ‖x - y‖ ^ 2 := by ring
    exact (hsq1.trans_eq hsq2).trans (mul_le_mul_of_nonneg_right hstep (sq_nonneg _))
  have hnorm_sq_1 : ‖Tx - xstar‖ ^ 2 ≤
      ‖x - xstar‖ ^ 2 - 2 * γ * ε * (‖x - y‖ ^ 2 + ‖y - xstar‖ ^ 2) := by
    linarith [hid_L, hid_R, hinner_split, hTxy_sq]
  have htri_sq : ‖x - xstar‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - xstar‖ ^ 2) := by
    have hadd : x - xstar = (x - y) + (y - xstar) := by abel
    have htri : ‖x - xstar‖ ≤ ‖x - y‖ + ‖y - xstar‖ := by rw [hadd]; exact norm_add_le _ _
    have hsq : ‖x - xstar‖ ^ 2 ≤ (‖x - y‖ + ‖y - xstar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [sq_nonneg (‖x - y‖ - ‖y - xstar‖)]
  have hnorm_sq_2 : ‖Tx - xstar‖ ^ 2 ≤ (1 - γ * ε) * ‖x - xstar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left htri_sq (mul_nonneg hγ.le hε.le)
    linarith
  have hle_norm : ‖Tx - xstar‖ ≤ Real.sqrt (1 - γ * ε) * ‖x - xstar‖ := by
    have hrhs_sq : (Real.sqrt (1 - γ * ε) * ‖x - xstar‖) ^ 2 = (1 - γ * ε) * ‖x - xstar‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hge1]
    have hrhs_nonneg : 0 ≤ Real.sqrt (1 - γ * ε) * ‖x - xstar‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact le_of_sq_le_sq (hnorm_sq_2.trans_eq hrhs_sq.symm) hrhs_nonneg
  exact ⟨hle_norm, hge1, hsqrt_lt⟩

end TsengFixedPoint

section ITAConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma ita_tendsto_rMod_mul_zero {ρ : ℝ → ℝ}
    (h0 : ρ 0 = 0) (hlim : Filter.Tendsto ρ (𝓝[>] 0) (𝓝 0)) (a : ℝ) (ha_nn : 0 ≤ a) :
    Filter.Tendsto (fun ε : ℝ ↦ ρ (ε * a)) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = 0
  · subst ha
    simp [h0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha)
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun ε : ℝ ↦ ε * a) := continuous_id.mul continuous_const
        simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos (mem_Ioi.mp hε) ha_pos
    exact hlim.comp hmul

private lemma ita_contraction_limsup {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B)
    {γ ε δ : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε)
    {x t : ℕ → H} (hseq : IsITASequenceWithError A B γ ε δ x t)
    {dstar : ℝ}
    (hdstar : Metric.infDist (tikhonovSumZero A B ε)
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) ≤ dstar) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
          Filter.atTop ≤
        δ * (1 + 2 * γ⁻¹ * ε⁻¹) + dstar := by
  let z : ℕ → H := fun k ↦ match k with
    | 0 => x 0
    | k + 1 => tsengOp A B γ ε (x k)
  let xstar : H := tikhonovSumZero A B ε
  let κ : ℝ := Real.sqrt (1 - γ * ε)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ1 : κ < 1 := (norm_tsengOp_sub_le hA hB_mono hB_lip hγ hε hstep 0).2.2
  have h1ge : 0 ≤ 1 - γ * ε := (norm_tsengOp_sub_le hA hB_mono hB_lip hγ hε hstep 0).2.1
  have hzx : ∀ k : ℕ, ‖x k - z k‖ ≤ δ := fun k ↦ by
    cases k with
    | zero => simpa [z] using hδ
    | succ k =>
        have hstep_k := hseq.1 k
        have hdiff : x (k + 1) - z (k + 1) = t (k + 1) := by
          dsimp only [z]
          rw [hstep_k, add_sub_cancel_left]
        rw [hdiff]
        exact hseq.2 k
  have hrec : ∀ k : ℕ, ‖z (k + 1) - xstar‖ ≤ κ * δ + κ * ‖z k - xstar‖ := fun k ↦ by
    have hstar := (norm_tsengOp_sub_le hA hB_mono hB_lip hγ hε hstep (x k)).1
    have htri : ‖x k - xstar‖ ≤ ‖z k - xstar‖ + ‖x k - z k‖ := by
      have hadd : x k - xstar = (z k - xstar) + (x k - z k) := by abel
      rw [hadd]
      exact norm_add_le _ _
    calc ‖z (k + 1) - xstar‖
        = ‖tsengOp A B γ ε (x k) - xstar‖ := rfl
      _ ≤ κ * ‖x k - xstar‖ := hstar
      _ ≤ κ * (‖z k - xstar‖ + ‖x k - z k‖) := mul_le_mul_of_nonneg_left htri hκ0
      _ ≤ κ * (‖z k - xstar‖ + δ) := by gcongr; exact hzx k
      _ = κ * δ + κ * ‖z k - xstar‖ := by ring
  have hz_bdd := isBoundedUnder_norm_sub_of_contraction hκ0 hκ1 hδ hrec
  have hz_lim := limsup_norm_sub_le_of_contraction hκ0 hκ1 hδ hrec
  have hκ_ratio : κ / (1 - κ) ≤ 2 * γ⁻¹ * ε⁻¹ := by
    have h1p_ge : κ ≤ 1 := hκ1.le
    have h1m2 : 1 - κ ^ 2 = γ * ε := by
      have hsq : κ ^ 2 = 1 - γ * ε := Real.sq_sqrt h1ge
      linarith
    have hmul : κ / (1 - κ) = κ * (1 + κ) / (1 - κ ^ 2) := by
      have h1p_pos : 0 < 1 + κ := by linarith
      have hden : 1 - κ ^ 2 = (1 - κ) * (1 + κ) := by ring
      rw [hden, mul_div_mul_right _ _ h1p_pos.ne']
    rw [hmul, h1m2]
    have hnum : κ * (1 + κ) ≤ 2 := by nlinarith
    have hge_pos : 0 < γ * ε := mul_pos hγ hε
    calc κ * (1 + κ) / (γ * ε) ≤ 2 / (γ * ε) := div_le_div_of_nonneg_right hnum hge_pos.le
      _ = 2 * γ⁻¹ * ε⁻¹ := by field_simp [hγ.ne', hε.ne']
  have hz_lim2 : Filter.limsup (fun k ↦ ‖z k - xstar‖) Filter.atTop ≤ δ * (2 * γ⁻¹ * ε⁻¹) :=
    hz_lim.trans (mul_le_mul_of_nonneg_left hκ_ratio hδ)
  obtain ⟨hbdd, hlim⟩ := limsup_infDist_le_of_approx (fun k _ ↦ hzx k) hz_bdd hz_lim2 hdstar
  refine ⟨hbdd, hlim.trans_eq ?_⟩
  ring

/-- **Repaired Theorem `\label{thm:ita}` (ITA convergence for fixed $\varepsilon, \delta > 0$)**:
under $R$-continuity of $(A + B)^{-1}$ at $0$ with radius $\sigma > 0$ and modulus $\rho$, if
$\gamma > 0$, $\gamma^2 L^2 \le 1 - 2\gamma\varepsilon$, and $\varepsilon a \le \sigma$ where
$a = \|P_S(0)\|$ ($S = \mathrm{zer}(A + B)$), then
$\limsup_{k \to \infty} d(x_k, S) \le \delta(1 + 2\gamma^{-1}\varepsilon^{-1}) +
\rho(\varepsilon a)$. -/
theorem ita_limsup_infDist_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B)
    (hS : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty)
    {γ ε δ σ : ℝ} {ρ : ℝ → ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε)
    (hR : MonotoneOperator.IsRContinuousAtWith
      (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 σ ρ)
    (hball : ε * ‖Metric.nearestPointProj
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖ ≤ σ)
    {x t : ℕ → H} (hseq : IsITASequenceWithError A B γ ε δ x t) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
          Filter.atTop ≤
        δ * (1 + 2 * γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj
            (MonotoneOperator.zeroSet
              (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖) := by
  let M : H → Set H := MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)
  have hM : MonotoneOperator.IsMaximalMonotone M := hA.add_ofFun_of_lipschitzWith hB_mono hB_lip
  let xstar : H := tikhonovSumZero A B ε
  have hxstar_norm :
      ‖-(ε • xstar) - 0‖ ≤ ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0‖ := by
    rw [sub_zero, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left (norm_tikhonovZero_le hM hS hε) hε.le
  have hmem_inv : xstar ∈ MonotoneOperator.opInv M (-(ε • xstar)) := by
    rw [MonotoneOperator.mem_opInv_iff]
    exact neg_smul_tikhonovZero_mem hM hε
  have hinf_le : Metric.infDist xstar (MonotoneOperator.zeroSet M) ≤
      ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0‖) := by
    have hop0 : MonotoneOperator.opInv M 0 = MonotoneOperator.zeroSet M := by
      ext z; simp
    have hd := hR.infDist_le (hxstar_norm.trans hball) hmem_inv
    rw [hop0] at hd
    have hmono := hR.2.2.1
    have hle_rho : ρ ‖-(ε • xstar) - 0‖ ≤
        ρ (ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0‖) :=
      hmono (mem_Ici.mpr (norm_nonneg _))
        (mem_Ici.mpr (mul_nonneg hε.le (norm_nonneg _))) hxstar_norm
    exact hd.trans hle_rho
  exact ita_contraction_limsup hA hB_mono hB_lip hγ hε hδ.le hstep hseq hinf_le

/-- Fixed-$\varepsilon$ ITA convergence under global $R$-continuity of $(A + B)^{-1}$ at $0$. -/
theorem ita_limsup_infDist_le_of_globallyRContinuous {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B)
    (hS : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty)
    {γ ε δ : ℝ} {ρ : ℝ → ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ)
    (hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε)
    (hR : MonotoneOperator.IsGloballyRContinuousAtWith
      (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 ρ)
    {x t : ℕ → H} (hseq : IsITASequenceWithError A B γ ε δ x t) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
          Filter.atTop ≤
        δ * (1 + 2 * γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj
            (MonotoneOperator.zeroSet
              (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖) := by
  let a : ℝ := ‖Metric.nearestPointProj
    (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖
  exact ita_limsup_infDist_le hA hB_mono hB_lip hS hγ hε hδ hstep
    (hR.isRContinuousAtWith (lt_of_lt_of_le zero_lt_one (le_max_left 1 (ε * a))))
    (le_max_right 1 (ε * a)) hseq

/-- **Second part of Theorem `\label{thm:ita}` ($\delta = \varepsilon^2$, $\varepsilon \to 0^+$)**:
assuming $(A + B)^{-1}$ is $R$-continuous at $0$, for every family `(x ε, t ε)` satisfying the
ITA step condition `γ > 0`, `(γ * L) ^ 2 ≤ 1 - 2 * γ * ε` (which holds eventually as `ε → 0⁺`
since `γ * L < 1`), with error bound `δ = ε ^ 2`, we have
`limsup_{k → ∞} d(x ε k, zer (A + B)) → 0` as `ε → 0⁺`. -/
theorem ita_tendsto_zero_of_delta_sq {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {L : ℝ≥0} (hB_mono : IsMonotoneOperator B)
    (hB_lip : LipschitzWith L B)
    (hS : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty)
    {γ : ℝ} (hγ : 0 < γ) (hγL : γ * (L : ℝ) < 1)
    (hR : MonotoneOperator.IsRContinuousAt
      (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0)
    {x t : ℝ → ℕ → H}
    (hseq : ∀ ε > 0, (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε →
      IsITASequenceWithError A B γ ε (ε ^ 2) (x ε) (t ε)) :
    Filter.Tendsto
      (fun ε ↦ Filter.limsup (fun k ↦ Metric.infDist (x ε k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
        Filter.atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S := MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))
  obtain ⟨σ, ρ, hRw⟩ := PaperLib.MonotoneOperator.isRContinuousAt_iff_exists_with.mp hR
  let a : ℝ := ‖Metric.nearestPointProj S 0‖
  have hσ : 0 < σ := hRw.2.1
  have h0 : ρ 0 = 0 := hRw.2.2.2.1
  have hlim : Filter.Tendsto ρ (𝓝[>] 0) (𝓝 0) := hRw.2.2.2.2.1
  have hstep_lim : (γ * (L : ℝ)) ^ 2 < 1 := by
    have hnn : 0 ≤ γ * (L : ℝ) := mul_nonneg hγ.le L.coe_nonneg
    nlinarith
  have hev_step : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε := by
    have hε0 : 0 < (1 - (γ * (L : ℝ)) ^ 2) / (2 * γ) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    have hmul : 2 * γ * ε ≤ 1 - (γ * (L : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hε.2.le (by positivity : 0 ≤ 2 * γ)
      have h2 : 2 * γ * ((1 - (γ * (L : ℝ)) ^ 2) / (2 * γ)) = 1 - (γ * (L : ℝ)) ^ 2 := by
        field_simp [hγ.ne']
      exact h1.trans_eq h2
    linarith
  have hev_small : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε * a ≤ σ := by
    by_cases ha : a = 0
    · filter_upwards [self_mem_nhdsWithin] with ε _
      rw [ha, mul_zero]
      exact hσ.le
    · have ha_pos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
      filter_upwards [Ioo_mem_nhdsGT (div_pos hσ ha_pos)] with ε hε
      exact ((mul_le_mul_of_nonneg_right hε.2.le ha_pos.le).trans_eq
        (div_mul_cancel₀ σ ha_pos.ne'))
  have hev_bound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x ε k) S) Filter.atTop ∧
      Filter.limsup (fun k ↦ Metric.infDist (x ε k) S) Filter.atTop ≤
        ε ^ 2 + 2 * γ⁻¹ * ε + ρ (ε * a) := by
    filter_upwards [self_mem_nhdsWithin, hev_step, hev_small] with ε hε_pos hε_step hε_ball
    have hε0 : 0 < ε := mem_Ioi.mp hε_pos
    obtain ⟨hbdd, hle⟩ := ita_limsup_infDist_le hA hB_mono hB_lip hS hγ hε0 (sq_pos_of_pos hε0)
      hε_step hRw hε_ball (hseq ε hε0 hε_step)
    have hnonneg : 0 ≤ Filter.limsup (fun k ↦ Metric.infDist (x ε k) S) Filter.atTop :=
      Filter.le_limsup_of_frequently_le
        (Filter.Frequently.of_forall fun _ ↦ Metric.infDist_nonneg) hbdd
    have hsimp : ε ^ 2 * (1 + 2 * γ⁻¹ * ε⁻¹) + ρ (ε * a) = ε ^ 2 + 2 * γ⁻¹ * ε + ρ (ε * a) := by
      have hmul : ε ^ 2 * (2 * γ⁻¹ * ε⁻¹) = 2 * γ⁻¹ * ε := by field_simp [hε0.ne']
      linarith [show ε ^ 2 * (1 + 2 * γ⁻¹ * ε⁻¹) = ε ^ 2 + ε ^ 2 * (2 * γ⁻¹ * ε⁻¹) by ring]
    exact ⟨hnonneg, hsimp ▸ hle⟩
  have hrho_lim : Filter.Tendsto (fun ε : ℝ ↦ ρ (ε * a)) (𝓝[>] 0) (𝓝 0) :=
    ita_tendsto_rMod_mul_zero h0 hlim a (norm_nonneg _)
  have hrhs_lim : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + 2 * γ⁻¹ * ε + ρ (ε * a))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpoly : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + 2 * γ⁻¹ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 + 2 * γ⁻¹ * ε) :=
        (continuous_pow 2).add (continuous_const.mul continuous_id)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpoly.add hrho_lim
  exact squeeze_zero' (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2) hrhs_lim

end ITAConvergence

section Witness

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: all hypotheses of
`ita_limsup_infDist_le` hold simultaneously with nonzero Lipschitz operator `B` (`L = 1 / 2`),
nonzero minimal-norm zero (`a = 1 ≠ 0`), and nonsummable constant-norm errors `‖t (k + 1)‖ = δ`. -/
theorem exists_ita_witness_euclideanFin2 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (L : ℝ≥0) (γ ε δ σ : ℝ) (ρ : ℝ → ℝ) (x t : ℕ → EuclideanSpace ℝ (Fin 2)),
      MonotoneOperator.IsMaximalMonotone A ∧
      IsMonotoneOperator B ∧
      LipschitzWith L B ∧
      0 < (L : ℝ) ∧
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))).Nonempty ∧
      0 < γ ∧ 0 < ε ∧ 0 < δ ∧
      (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε ∧
      MonotoneOperator.IsRContinuousAtWith
        (MonotoneOperator.opInv (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0 σ ρ ∧
      ε * ‖Metric.nearestPointProj
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖ ≤ σ ∧
      ‖Metric.nearestPointProj
        (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖ = 1 ∧
      IsITASequenceWithError A B γ ε δ x t ∧
      (∀ k : ℕ, ‖t (k + 1)‖ = δ) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k)
          (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))))
          Filter.atTop ≤
        δ * (1 + 2 * γ⁻¹ * ε⁻¹) +
          ρ (ε * ‖Metric.nearestPointProj
            (MonotoneOperator.zeroSet
              (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) 0‖) := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    !₂[(1 / 2 : ℝ) * (v 0 - 1), 0]
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    MonotoneOperator.ofFun f
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦
    !₂[(1 / 2 : ℝ) * (v 0 - 1), 0]
  let L : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hf_mono : IsMonotoneOperator f := fun u v ↦ by
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.isValue, f,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, mul_zero,
      add_zero]
    have hsq : (u 0 - v 0) * ((1 / 2 : ℝ) * (u 0 - 1) - (1 / 2 : ℝ) * (v 0 - 1)) =
        (1 / 2 : ℝ) * (u 0 - v 0) ^ 2 := by ring
    nlinarith [sq_nonneg (u 0 - v 0)]
  have hf_cont : Continuous f := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · have hc0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (v 0 - 1)) :=
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const)
      simpa [f] using hc0
    · have hc1 : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) := continuous_const
      simpa [f] using hc1
  have hA : MonotoneOperator.IsMaximalMonotone A :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hf_mono hf_cont
  have hB_mono : IsMonotoneOperator B := hf_mono
  have hB_lip : LipschitzWith L B := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hnormB : ‖B u - B v‖ = (1 / 2 : ℝ) * |u 0 - v 0| := by
      rw [EuclideanSpace.norm_eq]
      have hdiff0 : (B u - B v) 0 = (1 / 2 : ℝ) * (u 0 - v 0) := by
        dsimp only [B]; simp; ring
      have hdiff1 : (B u - B v) 1 = 0 := by dsimp only [B]; simp
      simp only [Fin.sum_univ_two, hdiff0, hdiff1, Real.norm_eq_abs, sq_abs, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hcoord : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) (0 : Fin 2)
    rw [hnormB]
    exact mul_le_mul_of_nonneg_left hcoord (by norm_num)
  let M : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)
  have hM : MonotoneOperator.IsMaximalMonotone M := hA.add_ofFun_of_lipschitzWith hB_mono hB_lip
  let z0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hz0_mem : z0 ∈ MonotoneOperator.zeroSet M := by
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨f z0, rfl, B z0, rfl, ?_⟩
    ext i
    fin_cases i <;> simp [f, B, z0]
  have hS : (MonotoneOperator.zeroSet M).Nonempty := ⟨z0, hz0_mem⟩
  have hM_mem_iff : ∀ u v : EuclideanSpace ℝ (Fin 2),
      v ∈ M u ↔ v = !₂[u 0 - 1, 0] := by
    intro u v
    rw [MonotoneOperator.mem_opAdd_iff]
    constructor
    · rintro ⟨_, rfl, _, rfl, rfl⟩
      ext i
      fin_cases i
      · simp [f, B]; ring
      · simp [f, B]
    · intro hv
      refine ⟨f u, rfl, B u, rfl, hv.trans ?_ |>.symm⟩
      ext i
      fin_cases i
      · simp [f, B]; ring
      · simp [f, B]
  have hproj : Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0 = z0 := by
    have hmem := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hS hM.isClosed_zeroSet
      hM.convex_zeroSet hz0_mem (v := -z0)).mp ?_
    · simpa using hmem
    · refine ⟨hz0_mem, fun z hz ↦ ?_⟩
      rw [MonotoneOperator.mem_zeroSet_iff, hM_mem_iff] at hz
      have hz0_eq : z 0 = 1 := by
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hz
        simp only [PiLp.zero_apply, Matrix.cons_val_zero] at h0
        linarith
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, z0, hz0_eq]
  have hnorm_proj : ‖Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0‖ = 1 := by
    rw [hproj, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, z0]
  have hR : MonotoneOperator.IsRContinuousAtWith (MonotoneOperator.opInv M) 0 1 (fun r ↦ r) := by
    have hid : Continuous (fun r : ℝ ↦ r) := continuous_id
    refine ⟨⟨z0, by simpa using hz0_mem⟩, zero_lt_one,
      fun _ _ _ _ hle ↦ hle, rfl,
      (hid.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    intro u _ v hv
    rw [MonotoneOperator.mem_opInv_iff, hM_mem_iff] at hv
    have huv0 : v 0 - 1 = u 0 := (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hv).symm
    have huv1 : u 1 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv
    let v0 : EuclideanSpace ℝ (Fin 2) := !₂[1, v 1]
    have hv0_mem : v0 ∈ MonotoneOperator.opInv M 0 := by
      rw [MonotoneOperator.mem_opInv_iff, hM_mem_iff]
      ext i
      fin_cases i <;> simp [v0]
    refine ⟨v0, hv0_mem, ?_⟩
    have hdiff : v - v0 = u := by
      ext i
      fin_cases i
      · simp [v0]; linarith
      · simp [v0, huv1]
    rw [hdiff, sub_zero]
  let γ : ℝ := 1
  let ε : ℝ := 1 / 4
  let δ : ℝ := 1 / 8
  let err : EuclideanSpace ℝ (Fin 2) := !₂[0, δ]
  let t : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ err
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 (fun _ prev ↦ tsengOp A B γ ε prev + err)
  have herr_norm : ‖err‖ = δ := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, err, δ]
  have hstep : (γ * (L : ℝ)) ^ 2 ≤ 1 - 2 * γ * ε := by
    change (1 * ((⟨1 / 2, _⟩ : ℝ≥0) : ℝ)) ^ 2 ≤ 1 - 2 * 1 * (1 / 4)
    norm_num
  have hL_pos : 0 < (L : ℝ) := by
    change 0 < ((⟨1 / 2, _⟩ : ℝ≥0) : ℝ)
    norm_num
  have hball : ε * ‖Metric.nearestPointProj (MonotoneOperator.zeroSet M) 0‖ ≤ 1 := by
    rw [hnorm_proj]
    norm_num [ε]
  have hseq : IsITASequenceWithError A B γ ε δ x t :=
    ⟨fun k ↦ rfl, fun k ↦ herr_norm.le⟩
  obtain ⟨_, hlim⟩ := ita_limsup_infDist_le hA hB_mono hB_lip hS (by norm_num [γ]) (by norm_num [ε])
    (by norm_num [δ]) hstep hR hball hseq
  exact ⟨A, B, L, γ, ε, δ, 1, fun r ↦ r, x, t, hA, hB_mono, hB_lip, hL_pos,
    hS, by norm_num, by norm_num, by norm_num, hstep, hR, hball, hnorm_proj, hseq,
    fun _ ↦ herr_norm, hlim⟩

end Witness

end Papers.arxiv_2606_01536
