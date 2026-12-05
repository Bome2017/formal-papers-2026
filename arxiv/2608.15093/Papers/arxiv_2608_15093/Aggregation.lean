module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Ahmad Edalatpanah, "The Awareness
   Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving
   Operational Core", arXiv:2608.15093 (v1), https://arxiv.org/abs/2608.15093v1, DOI:
   https://doi.org/10.22105/jfea.2026.582827.2294. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15093.Arithmetic
public import Papers.arxiv_2608_15093.ScalarProjection
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Role-Preserving Aggregation and the Aggregation Envelope

This module formalizes the weighted aggregation layer of Edalatpanah's *The Awareness Logic of
Ambiguity (ALA)* (`arXiv:2608.15093v1`), under standard Lean axioms. It develops the Hamacher-type
weighted permissive mean (ALA-WAM) and weighted conservative mean (ALA-WGM) over positive
normalized weight vectors in the open simplex $\Delta_+^{n-1}$, derives their coordinatewise
closed forms with explicit zero-absorbing harmonic boundary semantics, establishes idempotency,
closure, boundary $\varepsilon$-regularization, cognitive monotonicity, the Aggregation Envelope
Theorem with coordinatewise aggregation latitude, rolewise power-mean interpolation, and verifies
the numerical aggregation envelope example.

## Main declarations

- `alaWAM`, `alaWGM`: Hamacher-type weighted permissive mean $\bigoplus_{i=1}^n (w_i \odot A_i)$
  and weighted conservative mean $\bigotimes_{i=1}^n A_i^{w_i}$.
- `weightedPermissive`, `weightedHarmonic`, `alaWAM_closed_form`, `alaWGM_closed_form`:
  coordinatewise closed-form scalar formulas and boundary convention for ALA-WAM and ALA-WGM.
- `alaWAM_idempotent`, `alaWGM_idempotent`, `weightedPermissive_mem_unitInterval`,
  `weightedHarmonic_mem_unitInterval`: idempotency and unit-cube closure of weighted aggregation.
- `aggregation_zero_veto`, `epsRegularize`, `epsRegularizeState`, `epsRegularize_mono`,
  `epsRegularizeState_mono`: zero-absorbing veto semantics and interior
  $\varepsilon$-regularization $x \mapsto \min\{1 - \varepsilon, \max\{\varepsilon, x\}\}$ for
  $0 < \varepsilon < 1/2$.
- `alaWAM_mono`, `alaWGM_mono`: cognitive monotonicity of ALA-WAM and ALA-WGM.
- `weightedArithMean`, `weightedGeomMean`, `weightedHarmonic_le_weightedArithMean`,
  `weightedArithMean_le_weightedPermissive`, `scalar_envelope_inequality`,
  `aggregation_envelope_coords`, `aggregation_envelope`, `aggregationLatitude`,
  `aggregationLatitude_nonneg`: the Aggregation Envelope Theorem $A_{\mathbf{w}}^-
  \preceq_{\mathcal{A}} A_{\mathbf{w}}^+$ and nonnegative rolewise latitude vector.
- `weightedPowerMean`, `weightedPowerMean_mono`, `weightedPowerMean_mem_envelope`: rolewise
  weighted power-mean interpolation $M_{-1} \le M_p \le M_1 \le \mathrm{WPerm}$ for
  $p \in [-1, 1] \setminus \{0\}$.
- `aggregation_envelope_example`: exact harmonic coordinates, four-decimal rounding intervals for
  the permissive coordinates, and restraint-dominance of rolewise latitude for the two-state
  numerical example.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- `\label{rem:heterogeneous-aggregation-envelope}`: `rolewiseStandardize_envelope`.
- `\label{eq:weight-vector}`, and `\label{def:ala-wgm}`: `alaWAM`, `alaWGM`.
- `\label{eq:harmonic-convention}` and `\label{thm:closed-forms-wam-wgm}`: `weightedPermissive`,
  `weightedHarmonic`, `weightedHarmonic_of_pos`,
  `weightedHarmonic_of_exists_zero`, `alaWAM_closed_form`, `alaWGM_closed_form`.
- `\label{thm:aggregation-idempotency}`: `weightedPermissive_mem_unitInterval`,
  `weightedHarmonic_mem_unitInterval`, `alaWAM_idempotent`, `alaWGM_idempotent`.
- `\label{rem:boundary-aggregation}`: `aggregation_zero_veto`, `epsRegularize`,
  `epsRegularize_mono`, `epsRegularizeState`, `epsRegularizeState_mono`.
- `\label{thm:aggregation-monotonicity}`: `alaWAM_mono`, `alaWGM_mono`.
- `\label{thm:aggregation-envelope}`: `weightedArithMean`, `weightedGeomMean`,
  `weightedHarmonic_le_weightedArithMean`, `weightedArithMean_le_weightedPermissive`,
  `scalar_envelope_inequality`, `aggregation_envelope_coords`, `aggregation_envelope`,
  `aggregationLatitude`, `aggregationLatitude_nonneg`.
- `\label{ex:aggregation-envelope}`: `aggregation_envelope_example`.
- `\label{rem:power-mean}`: `weightedPowerMean`, `weightedPowerMean_neg_one`,
  `weightedPowerMean_one`, `weightedPowerMean_mono`, `weightedPowerMean_mem_envelope`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Heterogeneous Envelope Transport and Weighted Aggregation Operators -/

/-- Transport of a native heterogeneous aggregation envelope along an isotone rolewise
standardization interface: if $A^{\star,-} \preceq_{\mathcal{A}^\star} A^{\star,+}$ and every
native standardization map is monotone, then $\mathcal{R}(A^{\star,-}) \preceq_{\mathcal{A}}
\mathcal{R}(A^{\star,+})$. -/
theorem rolewiseStandardize_envelope {Lθ Lσ Lγ : Type*}
    [Preorder Lθ] [Preorder Lσ] [Preorder Lγ]
    {rθ : Lθ → unitInterval} {rσ : Lσ → unitInterval} {rγ : Lγ → unitInterval}
    (hθ : Monotone rθ) (hσ : Monotone rσ) (hγ : Monotone rγ)
    {Alow Ahigh : TypedALAState Lθ Lσ Lγ} (h : Alow ≤ Ahigh) :
    rolewiseStandardize rθ rσ rγ Alow ≤ rolewiseStandardize rθ rσ rγ Ahigh :=
  monotone_rolewiseStandardize hθ hσ hγ h

/-- The Hamacher-type ALA weighted permissive mean (ALA-WAM):
$A_{\mathbf{w}}^+ = \bigoplus_{i=1}^n (w_i \odot A_i)$ for a positive normalized weight vector
$\mathbf{w} \in \Delta_+^{n-1}$. -/
noncomputable def alaWAM {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) : ALAState :=
  naryAlaAdd (fun i ↦ alaSMul (w i) (le_of_lt (hw.1 i)) (A i))

/-- The Hamacher-type ALA weighted conservative mean (ALA-WGM):
$A_{\mathbf{w}}^- = \bigotimes_{i=1}^n A_i^{w_i}$ for a positive normalized weight vector
$\mathbf{w} \in \Delta_+^{n-1}$. -/
noncomputable def alaWGM {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) : ALAState :=
  naryAlaMul (fun i ↦ alaPow (A i) (w i) (le_of_lt (hw.1 i)))

/-! ### Closed-Form Scalar Functions and Coordinatewise Representation -/

/-- Weighted permissive scalar aggregator $1 - \prod_{i=1}^n (1 - x_i)^{w_i}$ on $[0, 1]^n$. -/
noncomputable def weightedPermissive {n : ℕ} (w : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  1 - ∏ i : Fin n, (1 - (x i : ℝ)) ^ w i

/-- Weighted harmonic scalar aggregator on $[0, 1]^n$, equal to
$\bigl(\sum_{i=1}^n w_i / x_i\bigr)^{-1}$ when all $x_i > 0$ and explicitly $0$ whenever at least
one coordinate vanishes. -/
noncomputable def weightedHarmonic {n : ℕ} (w : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ := by
  classical
  exact if ∀ i : Fin n, 0 < (x i : ℝ) then (∑ i : Fin n, w i / (x i : ℝ))⁻¹ else 0

/-- Evaluation of `weightedHarmonic` on strictly positive inputs. -/
lemma weightedHarmonic_of_pos {n : ℕ} (w : Fin n → ℝ) {x : Fin n → unitInterval}
    (hpos : ∀ i : Fin n, 0 < (x i : ℝ)) :
    weightedHarmonic w x = (∑ i : Fin n, w i / (x i : ℝ))⁻¹ := by
  classical
  rw [weightedHarmonic]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h

/-- Zero-absorbing boundary evaluation of `weightedHarmonic` when some input coordinate is $0$. -/
lemma weightedHarmonic_of_exists_zero {n : ℕ} (w : Fin n → ℝ) {x : Fin n → unitInterval}
    (hz : ∃ i : Fin n, x i = 0) :
    weightedHarmonic w x = 0 := by
  classical
  have hnot : ¬ ∀ i : Fin n, 0 < (x i : ℝ) := by
    rcases hz with ⟨i, hi⟩
    intro hall
    have h0 := hall i
    rw [hi] at h0
    exact lt_irrefl _ h0
  rw [weightedHarmonic]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Scalar bridge identifying the $n$-ary algebraic sum of weighted `sPow` terms with
`weightedPermissive`. -/
lemma coe_naryS_sPow {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    (naryS (fun i ↦ sPow (w i) (le_of_lt (hw.1 i)) (x i)) : ℝ) = weightedPermissive w x := by
  rw [coe_naryS, weightedPermissive]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact one_sub_coe_sPow_of_pos (hw.1 i) (x i)

/-- Scalar bridge identifying the $n$-ary Hamacher product of weighted `hPow` terms with
`weightedHarmonic`. -/
lemma coe_naryH_hPow {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    (naryH (fun i ↦ hPow (w i) (le_of_lt (hw.1 i)) (x i)) : ℝ) = weightedHarmonic w x := by
  by_cases hpos : ∀ i : Fin n, 0 < (x i : ℝ)
  · rw [weightedHarmonic_of_pos w hpos]
    have hypos : ∀ i : Fin n, 0 < (hPow (w i) (le_of_lt (hw.1 i)) (x i) : ℝ) :=
      fun i ↦ hPow_pos_of_pos (hw.1 i) (hpos i)
    have hinv := inv_coe_naryH hypos
    have hsum : ∑ i : Fin n, ((hPow (w i) (le_of_lt (hw.1 i)) (x i) : ℝ))⁻¹ =
        (n : ℝ) + (∑ i : Fin n, w i / (x i : ℝ)) - 1 := by
      have hterm : ∀ i : Fin n,
          ((hPow (w i) (le_of_lt (hw.1 i)) (x i) : ℝ))⁻¹ =
            1 + w i / (x i : ℝ) - w i := fun i ↦ by
        rw [inv_coe_hPow (hw.1 i) (hpos i), div_eq_mul_inv]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hw.2]
    rw [hsum] at hinv
    have hinv' : ((naryH (fun i ↦ hPow (w i) (le_of_lt (hw.1 i)) (x i)) : ℝ))⁻¹ =
        ∑ i : Fin n, w i / (x i : ℝ) := by
      linarith
    rw [← inv_inv (naryH (fun i ↦ hPow (w i) (le_of_lt (hw.1 i)) (x i)) : ℝ), hinv']
  · push Not at hpos
    rcases hpos with ⟨i, hi⟩
    have hx0 : x i = 0 := Subtype.ext (le_antisymm hi (unitInterval.nonneg (x i)))
    rw [weightedHarmonic_of_exists_zero w ⟨i, hx0⟩]
    have hy0 : ∃ j : Fin n, hPow (w j) (le_of_lt (hw.1 j)) (x j) = 0 :=
      ⟨i, (hPow_eq_zero_iff (hw.1 i)).mpr hx0⟩
    rw [naryH_eq_zero_of_exists_zero hy0]
    rfl

/-- Closed-form coordinate representation of ALA-WAM: valuation and contextual alignment combine
by `weightedPermissive`, while epistemic restraint combines by `weightedHarmonic`. -/
theorem alaWAM_closed_form {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    ((alaWAM w hw A).theta : ℝ) = weightedPermissive w (fun i ↦ (A i).theta) ∧
      ((alaWAM w hw A).sigma : ℝ) = weightedPermissive w (fun i ↦ (A i).sigma) ∧
      ((alaWAM w hw A).gamma : ℝ) = weightedHarmonic w (fun i ↦ (A i).gamma) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [alaWAM] using coe_naryS_sPow w hw (fun i ↦ (A i).theta)
  · simpa [alaWAM] using coe_naryS_sPow w hw (fun i ↦ (A i).sigma)
  · simpa [alaWAM] using coe_naryH_hPow w hw (fun i ↦ (A i).gamma)

/-- Closed-form coordinate representation of ALA-WGM: valuation and contextual alignment combine
by `weightedHarmonic`, while epistemic restraint combines by `weightedPermissive`. -/
theorem alaWGM_closed_form {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    ((alaWGM w hw A).theta : ℝ) = weightedHarmonic w (fun i ↦ (A i).theta) ∧
      ((alaWGM w hw A).sigma : ℝ) = weightedHarmonic w (fun i ↦ (A i).sigma) ∧
      ((alaWGM w hw A).gamma : ℝ) = weightedPermissive w (fun i ↦ (A i).gamma) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [alaWGM] using coe_naryH_hPow w hw (fun i ↦ (A i).theta)
  · simpa [alaWGM] using coe_naryH_hPow w hw (fun i ↦ (A i).sigma)
  · simpa [alaWGM] using coe_naryS_sPow w hw (fun i ↦ (A i).gamma)

/-! ### Idempotency and Closure -/

/-- Unit-interval closure of `weightedPermissive` for positive normalized weights. -/
theorem weightedPermissive_mem_unitInterval {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedPermissive w x ∈ unitInterval := by
  rw [← coe_naryS_sPow w hw x]
  exact Subtype.coe_prop _

/-- Unit-interval closure of `weightedHarmonic` for positive normalized weights. -/
theorem weightedHarmonic_mem_unitInterval {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedHarmonic w x ∈ unitInterval := by
  rw [← coe_naryH_hPow w hw x]
  exact Subtype.coe_prop _

/-- Idempotency of `weightedPermissive` on constant inputs in $[0, 1]$. -/
lemma weightedPermissive_const {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (x : unitInterval) :
    weightedPermissive w (fun _ ↦ x) = (x : ℝ) := by
  rw [weightedPermissive]
  by_cases h1 : (x : ℝ) = 1
  · have hn : 0 < n := openSimplex_nonempty_fin hw
    have hprod : ∏ i : Fin n, (1 - (x : ℝ)) ^ w i = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
      rw [h1, sub_self, Real.zero_rpow (hw.1 _).ne']
    rw [hprod, sub_zero, h1]
  · have hpos : 0 < 1 - (x : ℝ) := sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one x) h1)
    rw [← Real.rpow_sum_of_pos hpos, hw.2, Real.rpow_one]
    ring

/-- Idempotency of `weightedHarmonic` on constant inputs in $[0, 1]$. -/
lemma weightedHarmonic_const {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (x : unitInterval) :
    weightedHarmonic w (fun _ ↦ x) = (x : ℝ) := by
  by_cases h0 : x = 0
  · have hn : 0 < n := openSimplex_nonempty_fin hw
    rw [weightedHarmonic_of_exists_zero w ⟨⟨0, hn⟩, h0⟩, h0]
    rfl
  · have hpos : 0 < (x : ℝ) :=
      lt_of_le_of_ne (unitInterval.nonneg x) (fun h ↦ h0 (Subtype.ext h.symm))
    rw [weightedHarmonic_of_pos w (fun _ ↦ hpos), ← Finset.sum_div, hw.2, one_div, inv_inv]

/-- Idempotency of ALA-WAM: aggregating identical copies of $A \in \mathcal{A}$ returns $A$. -/
theorem alaWAM_idempotent {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n) (A : ALAState) :
    alaWAM w hw (fun _ ↦ A) = A := by
  have hcf := alaWAM_closed_form w hw (fun _ ↦ A)
  ext
  · rw [hcf.1, weightedPermissive_const hw]
  · rw [hcf.2.1, weightedPermissive_const hw]
  · rw [hcf.2.2, weightedHarmonic_const hw]

/-- Idempotency of ALA-WGM: aggregating identical copies of $A \in \mathcal{A}$ returns $A$. -/
theorem alaWGM_idempotent {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n) (A : ALAState) :
    alaWGM w hw (fun _ ↦ A) = A := by
  have hcf := alaWGM_closed_form w hw (fun _ ↦ A)
  ext
  · rw [hcf.1, weightedHarmonic_const hw]
  · rw [hcf.2.1, weightedHarmonic_const hw]
  · rw [hcf.2.2, weightedPermissive_const hw]

/-! ### Boundary Veto Semantics and $\varepsilon$-Regularization -/

/-- Zero-absorbing veto semantics of weighted harmonic coordinates: a single input with
$\gamma_i = 0$ forces the restraint coordinate of ALA-WAM to $0$, while a single input with
$\theta_i = 0$ or $\sigma_i = 0$ forces the corresponding coordinate of ALA-WGM to $0$. -/
theorem aggregation_zero_veto {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    ((∃ i, (A i).gamma = 0) → (alaWAM w hw A).gamma = 0) ∧
      ((∃ i, (A i).theta = 0) → (alaWGM w hw A).theta = 0) ∧
      ((∃ i, (A i).sigma = 0) → (alaWGM w hw A).sigma = 0) := by
  have hwam := alaWAM_closed_form w hw A
  have hwgm := alaWGM_closed_form w hw A
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ Subtype.ext ?_, fun h ↦ Subtype.ext ?_⟩
  · rw [hwam.2.2, weightedHarmonic_of_exists_zero w h]; rfl
  · rw [hwgm.1, weightedHarmonic_of_exists_zero w h]; rfl
  · rw [hwgm.2.1, weightedHarmonic_of_exists_zero w h]; rfl

/-- Boundary $\varepsilon$-regularization $x^{(\varepsilon)} =
\min\{1 - \varepsilon, \max\{\varepsilon, x\}\}$ mapping $[0, 1]$ into $[\varepsilon, 1 -
\varepsilon] \subset (0, 1)$ for $0 < \varepsilon < 1/2$. -/
noncomputable def epsRegularize (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (x : unitInterval) : unitInterval :=
  ⟨min (1 - ε) (max ε (x : ℝ)),
    le_min (by linarith) (le_trans h0.le (le_max_left _ _)),
    le_trans (min_le_left _ _) (by linarith)⟩

/-- Real-valued formula for boundary $\varepsilon$-regularization. -/
@[simp]
lemma coe_epsRegularize (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (x : unitInterval) :
    (epsRegularize ε h0 h1 x : ℝ) = min (1 - ε) (max ε (x : ℝ)) := rfl

/-- Lower bound $\varepsilon \le x^{(\varepsilon)}$ for boundary $\varepsilon$-regularization. -/
theorem eps_le_epsRegularize (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (x : unitInterval) :
    ε ≤ (epsRegularize ε h0 h1 x : ℝ) :=
  le_min (by linarith) (le_max_left _ _)

/-- Upper bound $x^{(\varepsilon)} \le 1 - \varepsilon$ for boundary
$\varepsilon$-regularization. -/
theorem epsRegularize_le_one_sub (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (x : unitInterval) :
    (epsRegularize ε h0 h1 x : ℝ) ≤ 1 - ε :=
  min_le_left _ _

/-- Strict positivity $0 < x^{(\varepsilon)}$ of boundary $\varepsilon$-regularization,
preventing absorbing zero vetoes in harmonic aggregation. -/
theorem epsRegularize_pos (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (x : unitInterval) :
    0 < (epsRegularize ε h0 h1 x : ℝ) :=
  lt_of_lt_of_le h0 (eps_le_epsRegularize ε h0 h1 x)

/-- Strict upper bound $x^{(\varepsilon)} < 1$ of boundary $\varepsilon$-regularization. -/
theorem epsRegularize_lt_one (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) (x : unitInterval) :
    (epsRegularize ε h0 h1 x : ℝ) < 1 :=
  lt_of_le_of_lt (epsRegularize_le_one_sub ε h0 h1 x) (by linarith)

/-- Monotonicity of boundary $\varepsilon$-regularization on $[0, 1]$. -/
theorem epsRegularize_mono (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Monotone (epsRegularize ε h0 h1) := fun _ _ hxy ↦
  min_le_min_left _ (max_le_max_left _ hxy)

/-- Coordinatewise boundary $\varepsilon$-regularization on ALA states. -/
noncomputable def epsRegularizeState (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2)
    (A : ALAState) : ALAState :=
  ⟨epsRegularize ε h0 h1 A.theta, epsRegularize ε h0 h1 A.sigma, epsRegularize ε h0 h1 A.gamma⟩

/-- Coordinatewise boundary $\varepsilon$-regularization preserves the ALA cognitive order. -/
theorem epsRegularizeState_mono (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    Monotone (epsRegularizeState ε h0 h1) := fun _ _ hAB ↦
  ⟨epsRegularize_mono ε h0 h1 hAB.1,
    epsRegularize_mono ε h0 h1 hAB.2.1,
    epsRegularize_mono ε h0 h1 hAB.2.2⟩

/-! ### Cognitive Monotonicity of Aggregation -/

/-- Cognitive monotonicity of ALA-WAM: if $A_i \preceq_{\mathcal{A}} B_i$ for all $i$, then
$\mathrm{WAM}_{\mathcal{A},\mathbf{w}}(A) \preceq_{\mathcal{A}}
\mathrm{WAM}_{\mathcal{A},\mathbf{w}}(B)$. -/
theorem alaWAM_mono {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    {A B : Fin n → ALAState} (h : ∀ i, A i ≤ B i) :
    alaWAM w hw A ≤ alaWAM w hw B :=
  naryAlaAdd_mono fun i ↦ alaSMul_mono (le_of_lt (hw.1 i)) (h i)

/-- Cognitive monotonicity of ALA-WGM: if $A_i \preceq_{\mathcal{A}} B_i$ for all $i$, then
$\mathrm{WGM}_{\mathcal{A},\mathbf{w}}(A) \preceq_{\mathcal{A}}
\mathrm{WGM}_{\mathcal{A},\mathbf{w}}(B)$. -/
theorem alaWGM_mono {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    {A B : Fin n → ALAState} (h : ∀ i, A i ≤ B i) :
    alaWGM w hw A ≤ alaWGM w hw B :=
  naryAlaMul_mono fun i ↦ alaPow_mono (le_of_lt (hw.1 i)) (h i)

/-! ### The Aggregation Envelope Theorem and Rolewise Latitude -/

/-- Weighted arithmetic mean $\sum_{i=1}^n w_i x_i$ on $[0, 1]^n$. -/
def weightedArithMean {n : ℕ} (w : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  ∑ i : Fin n, w i * (x i : ℝ)

/-- Weighted geometric mean $\prod_{i=1}^n x_i^{w_i}$ on $[0, 1]^n$. -/
noncomputable def weightedGeomMean {n : ℕ} (w : Fin n → ℝ) (x : Fin n → unitInterval) : ℝ :=
  ∏ i : Fin n, (x i : ℝ) ^ w i

/-- The weighted harmonic mean does not exceed the weighted geometric mean on $[0, 1]^n$. -/
theorem weightedHarmonic_le_weightedGeomMean {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedHarmonic w x ≤ weightedGeomMean w x := by
  by_cases hpos : ∀ i : Fin n, 0 < (x i : ℝ)
  · rw [weightedHarmonic_of_pos w hpos, weightedGeomMean]
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ ((x i : ℝ))⁻¹)
      (fun i _ ↦ (hw.1 i).le) hw.2 (fun i _ ↦ inv_nonneg.mpr (hpos i).le)
    have hprod_pos : 0 < ∏ i : Fin n, (x i : ℝ) ^ w i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _
    have hprod_inv : ∏ i : Fin n, ((x i : ℝ))⁻¹ ^ w i = (∏ i : Fin n, (x i : ℝ) ^ w i)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ Real.inv_rpow (hpos i).le (w i)
    have hsum_eq : ∑ i : Fin n, w i * ((x i : ℝ))⁻¹ = ∑ i : Fin n, w i / (x i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv (w i) (x i : ℝ)).symm
    rw [hprod_inv, hsum_eq] at hgm
    have hinv_le := inv_anti₀ (inv_pos.mpr hprod_pos) hgm
    rwa [inv_inv] at hinv_le
  · push Not at hpos
    rcases hpos with ⟨i, hi⟩
    have hx0 : x i = 0 := Subtype.ext (le_antisymm hi (unitInterval.nonneg (x i)))
    rw [weightedHarmonic_of_exists_zero w ⟨i, hx0⟩, weightedGeomMean]
    exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (unitInterval.nonneg (x j)) (w j)

/-- The weighted geometric mean does not exceed the weighted arithmetic mean on $[0, 1]^n$. -/
theorem weightedGeomMean_le_weightedArithMean {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedGeomMean w x ≤ weightedArithMean w x :=
  Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ (x i : ℝ))
    (fun i _ ↦ (hw.1 i).le) hw.2 (fun i _ ↦ unitInterval.nonneg (x i))

/-- The weighted harmonic mean does not exceed the weighted arithmetic mean on $[0, 1]^n$. -/
theorem weightedHarmonic_le_weightedArithMean {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedHarmonic w x ≤ weightedArithMean w x :=
  le_trans (weightedHarmonic_le_weightedGeomMean w hw x)
    (weightedGeomMean_le_weightedArithMean w hw x)

/-- The weighted arithmetic mean does not exceed the weighted permissive aggregator on $[0, 1]^n$.
-/
theorem weightedArithMean_le_weightedPermissive {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedArithMean w x ≤ weightedPermissive w x := by
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ 1 - (x i : ℝ))
    (fun i _ ↦ (hw.1 i).le) hw.2 (fun i _ ↦ sub_nonneg.mpr (unitInterval.le_one (x i)))
  have hsum : ∑ i : Fin n, w i * (1 - (x i : ℝ)) = 1 - weightedArithMean w x := by
    rw [weightedArithMean]
    have hsplit : ∑ i : Fin n, w i * (1 - (x i : ℝ)) =
        (∑ i : Fin n, w i) - ∑ i : Fin n, w i * (x i : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hw.2]
  rw [hsum] at hgm
  rw [weightedPermissive]
  linarith

/-- Scalar envelope inequality: the weighted harmonic mean is bounded above by the weighted
permissive aggregator on $[0, 1]^n$ for every weight vector in $\Delta_+^{n-1}$. -/
theorem scalar_envelope_inequality {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (x : Fin n → unitInterval) :
    weightedHarmonic w x ≤ weightedPermissive w x :=
  le_trans (weightedHarmonic_le_weightedArithMean w hw x)
    (weightedArithMean_le_weightedPermissive w hw x)

/-- Coordinatewise form of the Aggregation Envelope Theorem:
$\theta_{\mathbf{w}}^- \le \theta_{\mathbf{w}}^+$,
$\sigma_{\mathbf{w}}^- \le \sigma_{\mathbf{w}}^+$, and
$\gamma_{\mathbf{w}}^+ \le \gamma_{\mathbf{w}}^-$. -/
theorem aggregation_envelope_coords {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    (alaWGM w hw A).theta ≤ (alaWAM w hw A).theta ∧
      (alaWGM w hw A).sigma ≤ (alaWAM w hw A).sigma ∧
      (alaWAM w hw A).gamma ≤ (alaWGM w hw A).gamma := by
  have hwam := alaWAM_closed_form w hw A
  have hwgm := alaWGM_closed_form w hw A
  refine ⟨?_, ?_, ?_⟩
  · change ((alaWGM w hw A).theta : ℝ) ≤ ((alaWAM w hw A).theta : ℝ)
    rw [hwgm.1, hwam.1]
    exact scalar_envelope_inequality w hw (fun i ↦ (A i).theta)
  · change ((alaWGM w hw A).sigma : ℝ) ≤ ((alaWAM w hw A).sigma : ℝ)
    rw [hwgm.2.1, hwam.2.1]
    exact scalar_envelope_inequality w hw (fun i ↦ (A i).sigma)
  · change ((alaWAM w hw A).gamma : ℝ) ≤ ((alaWGM w hw A).gamma : ℝ)
    rw [hwam.2.2, hwgm.2.2]
    exact scalar_envelope_inequality w hw (fun i ↦ (A i).gamma)

/-- **Aggregation Envelope Theorem**: for every finite family of ALA states and every positive
normalized weight vector, the conservative aggregate lies cognitively below the permissive
aggregate: $A_{\mathbf{w}}^- \preceq_{\mathcal{A}} A_{\mathbf{w}}^+$. -/
theorem aggregation_envelope {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    alaWGM w hw A ≤ alaWAM w hw A :=
  ala_le_iff.mpr (aggregation_envelope_coords w hw A)

/-- Coordinatewise aggregation latitude vector
$\Delta_{\mathbf{w}} = (\theta_{\mathbf{w}}^+ - \theta_{\mathbf{w}}^-,
\sigma_{\mathbf{w}}^+ - \sigma_{\mathbf{w}}^-,
\gamma_{\mathbf{w}}^- - \gamma_{\mathbf{w}}^+)$, recording role by role the spread between the
conservative and permissive endpoints of the aggregation envelope. -/
noncomputable def aggregationLatitude {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) : ℝ × ℝ × ℝ :=
  (((alaWAM w hw A).theta : ℝ) - ((alaWGM w hw A).theta : ℝ),
   ((alaWAM w hw A).sigma : ℝ) - ((alaWGM w hw A).sigma : ℝ),
   ((alaWGM w hw A).gamma : ℝ) - ((alaWAM w hw A).gamma : ℝ))

/-- Every coordinate of the aggregation latitude vector $\Delta_{\mathbf{w}}$ is nonnegative. -/
theorem aggregationLatitude_nonneg {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : Fin n → ALAState) :
    0 ≤ (aggregationLatitude w hw A).1 ∧
      0 ≤ (aggregationLatitude w hw A).2.1 ∧
      0 ≤ (aggregationLatitude w hw A).2.2 := by
  have hcoords := aggregation_envelope_coords w hw A
  exact ⟨sub_nonneg.mpr hcoords.1, sub_nonneg.mpr hcoords.2.1, sub_nonneg.mpr hcoords.2.2⟩

/-- Constant input families have zero aggregation latitude in every role. -/
theorem aggregationLatitude_const_eq_zero {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    (A : ALAState) :
    aggregationLatitude w hw (fun _ ↦ A) = (0, 0, 0) := by
  simp [aggregationLatitude, alaWAM_idempotent, alaWGM_idempotent]

/-! ### Rolewise Power-Mean Interpolation -/

/-- Weighted power mean $M_p(x; \mathbf{w}) = \bigl(\sum_{i=1}^n w_i x_i^p\bigr)^{1/p}$ on
$[0, 1]^n$. -/
noncomputable def weightedPowerMean (p : ℝ) {n : ℕ} (w : Fin n → ℝ)
    (x : Fin n → unitInterval) : ℝ :=
  (∑ i : Fin n, w i * (x i : ℝ) ^ p) ^ p⁻¹

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_weighted_rpow_pos {n : ℕ} {w y : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (hy : ∀ i, 0 < y i) (p : ℝ) :
    0 < ∑ i : Fin n, w i * (y i) ^ p := by
  have hn : 0 < n := openSimplex_nonempty_fin hw
  let i0 : Fin n := ⟨0, hn⟩
  have hle : w i0 * (y i0) ^ p ≤ ∑ i : Fin n, w i * (y i) ^ p :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw.1 i).le (Real.rpow_nonneg (hy i).le p))
      (Finset.mem_univ i0)
  exact lt_of_lt_of_le (mul_pos (hw.1 i0) (Real.rpow_pos_of_pos (hy i0) p)) hle

private lemma geom_le_rpow_weighted {n : ℕ} {w y : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (hy : ∀ i, 0 < y i) {p : ℝ} (hp : 0 < p) :
    ∏ i : Fin n, (y i) ^ w i ≤ (∑ i : Fin n, w i * (y i) ^ p) ^ p⁻¹ := by
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun i ↦ (y i) ^ p)
    (fun i _ ↦ (hw.1 i).le) hw.2 (fun i _ ↦ Real.rpow_nonneg (hy i).le p)
  have hprod_nn : 0 ≤ ∏ i : Fin n, (y i) ^ w i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy i).le _
  have hprod : ∏ i : Fin n, ((y i) ^ p) ^ w i = (∏ i : Fin n, (y i) ^ w i) ^ p := by
    rw [finset_prod_rpow _ _ (fun i _ ↦ Real.rpow_nonneg (hy i).le _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hy i).le, ← Real.rpow_mul (hy i).le, mul_comm]
  rw [hprod] at hgm
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn p) hgm (inv_nonneg.mpr hp.le)
  rwa [Real.rpow_rpow_inv hprod_nn hp.ne'] at hle

private lemma rpow_weighted_mono {n : ℕ} {w y : Fin n → ℝ} (hw : w ∈ openSimplex n)
    (hy : ∀ i, 0 < y i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i : Fin n, w i * (y i) ^ p) ^ p⁻¹ ≤ (∑ i : Fin n, w i * (y i) ^ q) ^ q⁻¹ := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hr := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun i ↦ (y i) ^ p)
    (fun i _ ↦ (hw.1 i).le) hw.2 (fun i _ ↦ Real.rpow_nonneg (hy i).le p) hqp
  have hsum_eq : ∑ i : Fin n, w i * ((y i) ^ p) ^ (q / p) = ∑ i : Fin n, w i * (y i) ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hy i).le, mul_div_cancel₀ q hp.ne']
  rw [hsum_eq] at hr
  have hsum_nn : 0 ≤ ∑ i : Fin n, w i * (y i) ^ p := (sum_weighted_rpow_pos hw hy p).le
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hr (inv_nonneg.mpr hq.le)
  have hexp : q / p * q⁻¹ = p⁻¹ := by field_simp [hp.ne', hq.ne']
  rwa [← Real.rpow_mul hsum_nn, hexp] at hle

private lemma weightedPowerMean_eq_inv_neg {n : ℕ} {w : Fin n → ℝ} (hw : w ∈ openSimplex n)
    {x : Fin n → unitInterval} (hpos : ∀ i : Fin n, 0 < (x i : ℝ)) (p : ℝ) :
    weightedPowerMean p w x = ((∑ i : Fin n, w i * ((x i : ℝ))⁻¹ ^ (-p)) ^ (-p)⁻¹)⁻¹ := by
  rw [weightedPowerMean]
  have hsum_eq : ∑ i : Fin n, w i * ((x i : ℝ))⁻¹ ^ (-p) = ∑ i : Fin n, w i * (x i : ℝ) ^ p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.inv_rpow (hpos i).le, ← Real.rpow_neg (hpos i).le, neg_neg]
  rw [hsum_eq, ← Real.rpow_neg (sum_weighted_rpow_pos hw hpos p).le, inv_neg, neg_neg]

/-- At exponent $p = -1$ on strictly positive inputs, the weighted power mean recovers the
weighted harmonic mean. -/
theorem weightedPowerMean_neg_one {n : ℕ} (w : Fin n → ℝ) {x : Fin n → unitInterval}
    (hpos : ∀ i : Fin n, 0 < (x i : ℝ)) :
    weightedPowerMean (-1) w x = weightedHarmonic w x := by
  rw [weightedPowerMean, weightedHarmonic_of_pos w hpos]
  have hsum : ∑ i : Fin n, w i * (x i : ℝ) ^ (-1 : ℝ) = ∑ i : Fin n, w i / (x i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [hsum, inv_neg, inv_one, Real.rpow_neg_one]

/-- At exponent $p = 1$, the weighted power mean recovers the weighted arithmetic mean. -/
theorem weightedPowerMean_one {n : ℕ} (w : Fin n → ℝ) (x : Fin n → unitInterval) :
    weightedPowerMean 1 w x = weightedArithMean w x := by
  simp [weightedPowerMean, weightedArithMean]

/-- Monotonicity of the weighted power mean in the exponent $p$: for $p \le q$ with $p, q \ne 0$
and strictly positive inputs $x_i > 0$, $M_p(x; \mathbf{w}) \le M_q(x; \mathbf{w})$. -/
theorem weightedPowerMean_mono {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    {x : Fin n → unitInterval} (hpos : ∀ i : Fin n, 0 < (x i : ℝ))
    {p q : ℝ} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p ≤ q) :
    weightedPowerMean p w x ≤ weightedPowerMean q w x := by
  have hinv_pos : ∀ i : Fin n, 0 < ((x i : ℝ))⁻¹ := fun i ↦ inv_pos.mpr (hpos i)
  rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
  · rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · rw [weightedPowerMean_eq_inv_neg hw hpos p, weightedPowerMean_eq_inv_neg hw hpos q]
      have hpos_q : 0 < (∑ i : Fin n, w i * ((x i : ℝ))⁻¹ ^ (-q)) ^ (-q)⁻¹ :=
        Real.rpow_pos_of_pos (sum_weighted_rpow_pos hw hinv_pos (-q)) _
      exact inv_anti₀ hpos_q
        (rpow_weighted_mono hw hinv_pos (neg_pos.mpr hq_neg) (neg_le_neg hpq))
    · have hleft : weightedPowerMean p w x ≤ weightedGeomMean w x := by
        rw [weightedPowerMean_eq_inv_neg hw hpos p, weightedGeomMean]
        have hgm := geom_le_rpow_weighted hw hinv_pos (neg_pos.mpr hp_neg)
        have hprod_pos : 0 < ∏ i : Fin n, (x i : ℝ) ^ w i :=
          Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _
        have hprod_inv : ∏ i : Fin n, ((x i : ℝ))⁻¹ ^ w i =
            (∏ i : Fin n, (x i : ℝ) ^ w i)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ Real.inv_rpow (hpos i).le (w i)
        rw [hprod_inv] at hgm
        have hinv_le := inv_anti₀ (inv_pos.mpr hprod_pos) hgm
        rwa [inv_inv] at hinv_le
      have hright : weightedGeomMean w x ≤ weightedPowerMean q w x :=
        geom_le_rpow_weighted hw hpos hq_pos
      exact le_trans hleft hright
  · exact rpow_weighted_mono hw hpos hp_pos hpq

/-- Rolewise power-mean interpolation within the scalar aggregation envelope: for every
$p \in [-1, 1] \setminus \{0\}$ and strictly positive inputs $x_i > 0$,
$M_{-1}(x; \mathbf{w}) \le M_p(x; \mathbf{w}) \le M_1(x; \mathbf{w}) \le
\mathrm{WPerm}(x; \mathbf{w})$. -/
theorem weightedPowerMean_mem_envelope {n : ℕ} (w : Fin n → ℝ) (hw : w ∈ openSimplex n)
    {x : Fin n → unitInterval} (hpos : ∀ i : Fin n, 0 < (x i : ℝ))
    {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hp0 : p ≠ 0) :
    weightedHarmonic w x ≤ weightedPowerMean p w x ∧
      weightedPowerMean p w x ≤ weightedArithMean w x ∧
      weightedArithMean w x ≤ weightedPermissive w x := by
  refine ⟨?_, ?_, weightedArithMean_le_weightedPermissive w hw x⟩
  · rw [← weightedPowerMean_neg_one w hpos]
    exact weightedPowerMean_mono w hw hpos (by norm_num) hp0 hp.1
  · rw [← weightedPowerMean_one w x]
    exact weightedPowerMean_mono w hw hpos hp0 one_ne_zero hp.2

/-! ### Numerical Aggregation Envelope Example -/

private lemma rpow_three_fifths_two_fifths_pow_five {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ ((3 : ℝ) / 5) * b ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = a ^ (3 : ℕ) * b ^ (2 : ℕ) := by
  rw [mul_pow, ← Real.rpow_natCast (a ^ ((3 : ℝ) / 5)), ← Real.rpow_natCast (b ^ ((2 : ℝ) / 5)),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  norm_num

private lemma one_sub_prod_bounds {a b lo hi : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hhi : 0 ≤ 1 - lo)
    (h1 : (1 - hi) ^ (5 : ℕ) < a ^ (3 : ℕ) * b ^ (2 : ℕ))
    (h2 : a ^ (3 : ℕ) * b ^ (2 : ℕ) < (1 - lo) ^ (5 : ℕ)) :
    lo < 1 - a ^ ((3 : ℝ) / 5) * b ^ ((2 : ℝ) / 5) ∧
      1 - a ^ ((3 : ℝ) / 5) * b ^ ((2 : ℝ) / 5) < hi := by
  set P : ℝ := a ^ ((3 : ℝ) / 5) * b ^ ((2 : ℝ) / 5)
  have hP0 : 0 ≤ P := mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have hP5 : P ^ (5 : ℕ) = a ^ (3 : ℕ) * b ^ (2 : ℕ) :=
    rpow_three_fifths_two_fifths_pow_five ha hb
  have hgt : 1 - hi < P := by
    by_contra h
    push Not at h
    have hpow := pow_le_pow_left₀ hP0 h 5
    rw [hP5] at hpow
    linarith
  have hlt : P < 1 - lo := by
    by_contra h
    push Not at h
    have hpow := pow_le_pow_left₀ hhi h 5
    rw [hP5] at hpow
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Verification of the two-state numerical aggregation envelope example with
$A_1 = (0.80, 0.60, 0.20)$, $A_2 = (0.50, 0.90, 0.60)$, and $\mathbf{w} = (0.6, 0.4)$: exact
harmonic coordinates ($\gamma_{\mathbf{w}}^+ = 3/11$, $\theta_{\mathbf{w}}^- = 20/31$,
$\sigma_{\mathbf{w}}^- = 9/13$), four-decimal rounding intervals for the permissive coordinates
($\theta_{\mathbf{w}}^+ \approx 0.7115$, $\sigma_{\mathbf{w}}^+ \approx 0.7703$,
$\gamma_{\mathbf{w}}^- \approx 0.3937$), and largest rolewise latitude in epistemic restraint. -/
theorem aggregation_envelope_example :
    let A : Fin 2 → ALAState := ![
      ⟨⟨4 / 5, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨1 / 5, by norm_num, by norm_num⟩⟩,
      ⟨⟨1 / 2, by norm_num, by norm_num⟩,
       ⟨9 / 10, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩⟩]
    let w : Fin 2 → ℝ := ![3 / 5, 2 / 5]
    ∃ hw : w ∈ openSimplex 2,
      ((alaWAM w hw A).gamma : ℝ) = 3 / 11 ∧
      ((alaWGM w hw A).theta : ℝ) = 20 / 31 ∧
      ((alaWGM w hw A).sigma : ℝ) = 9 / 13 ∧
      (71145 / 100000 < ((alaWAM w hw A).theta : ℝ) ∧
        ((alaWAM w hw A).theta : ℝ) < 7115 / 10000) ∧
      (77025 / 100000 < ((alaWAM w hw A).sigma : ℝ) ∧
        ((alaWAM w hw A).sigma : ℝ) < 7703 / 10000) ∧
      (3937 / 10000 < ((alaWGM w hw A).gamma : ℝ) ∧
        ((alaWGM w hw A).gamma : ℝ) < 39375 / 100000) ∧
      (aggregationLatitude w hw A).1 < (aggregationLatitude w hw A).2.2 ∧
      (aggregationLatitude w hw A).2.1 < (aggregationLatitude w hw A).2.2 := by
  intro A w
  have hw : w ∈ openSimplex 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w]
    · norm_num [Fin.sum_univ_two, w]
  refine ⟨hw, ?_⟩
  have hwam := alaWAM_closed_form w hw A
  have hwgm := alaWGM_closed_form w hw A
  have hγp : ((alaWAM w hw A).gamma : ℝ) = 3 / 11 := by
    rw [hwam.2.2, weightedHarmonic_of_pos w]
    · simp only [Fin.sum_univ_two, w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · intro i; fin_cases i <;> norm_num [A]
  have hθm : ((alaWGM w hw A).theta : ℝ) = 20 / 31 := by
    rw [hwgm.1, weightedHarmonic_of_pos w]
    · simp only [Fin.sum_univ_two, w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · intro i; fin_cases i <;> norm_num [A]
  have hσm : ((alaWGM w hw A).sigma : ℝ) = 9 / 13 := by
    rw [hwgm.2.1, weightedHarmonic_of_pos w]
    · simp only [Fin.sum_univ_two, w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · intro i; fin_cases i <;> norm_num [A]
  have hθp : 71145 / 100000 < ((alaWAM w hw A).theta : ℝ) ∧
      ((alaWAM w hw A).theta : ℝ) < 7115 / 10000 := by
    rw [hwam.1, weightedPermissive, Fin.prod_univ_two]
    have hval : 1 - (1 - ((A 0).theta : ℝ)) ^ w 0 * (1 - ((A 1).theta : ℝ)) ^ w 1 =
        1 - (1 / 5 : ℝ) ^ ((3 : ℝ) / 5) * (1 / 2 : ℝ) ^ ((2 : ℝ) / 5) := by
      simp only [w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hval]
    exact one_sub_prod_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hσp : 77025 / 100000 < ((alaWAM w hw A).sigma : ℝ) ∧
      ((alaWAM w hw A).sigma : ℝ) < 7703 / 10000 := by
    rw [hwam.2.1, weightedPermissive, Fin.prod_univ_two]
    have hval : 1 - (1 - ((A 0).sigma : ℝ)) ^ w 0 * (1 - ((A 1).sigma : ℝ)) ^ w 1 =
        1 - (2 / 5 : ℝ) ^ ((3 : ℝ) / 5) * (1 / 10 : ℝ) ^ ((2 : ℝ) / 5) := by
      simp only [w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hval]
    exact one_sub_prod_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hγm : 3937 / 10000 < ((alaWGM w hw A).gamma : ℝ) ∧
      ((alaWGM w hw A).gamma : ℝ) < 39375 / 100000 := by
    rw [hwgm.2.2, weightedPermissive, Fin.prod_univ_two]
    have hval : 1 - (1 - ((A 0).gamma : ℝ)) ^ w 0 * (1 - ((A 1).gamma : ℝ)) ^ w 1 =
        1 - (4 / 5 : ℝ) ^ ((3 : ℝ) / 5) * (2 / 5 : ℝ) ^ ((2 : ℝ) / 5) := by
      simp only [w, A, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hval]
    exact one_sub_prod_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨hγp, hθm, hσm, hθp, hσp, hγm, ?_, ?_⟩
  · dsimp [aggregationLatitude]
    linarith [hγp, hθm, hθp.2, hγm.1]
  · dsimp [aggregationLatitude]
    linarith [hγp, hσm, hσp.2, hγm.1]

end Papers.arxiv_2608_15093
