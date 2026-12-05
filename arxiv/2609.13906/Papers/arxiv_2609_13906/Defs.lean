module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, "Failure of Rockafellar's
   Sum Conjecture via an Explicit Non-(FPV) Operator", arXiv:2609.13906,
   https://arxiv.org/abs/2609.13906v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.BanachDual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Sign

/-!
# Definitions for the Explicit Non-(FPV) Operator on $c_0(\mathbb{N}_0 \times \mathbb{N})$

This module defines the countable index set $I = \mathbb{N}_0 \times \mathbb{N}$ (`Index`, with
zero-based second index `j : ℕ` representing the paper's 1-based coordinate `j + 1`), the Banach
space $X = c_0(I)$ (`SpaceX`), its isometric dual $\ell^1(I)$ (`DualL1`), the explicit coordinate
formula (`botCoord`), the operator domain $D \subseteq X$ (`botDomain`), the set-valued dual
monotone operator $A : X \rightrightarrows X^*$ (`botOperator`), the explicit domain family
(`examplePoint`), and the closed half-space $C = \{x \in X : x_{0,1} \ge -1\}$ (`halfSpaceC`).

## Main declarations

- `Papers.arxiv_2609_13906.Index`, `Papers.arxiv_2609_13906.SpaceX`,
  `Papers.arxiv_2609_13906.DualL1`: index set $I = \mathbb{N}_0 \times \mathbb{N}$,
  $X = c_0(I)$, and $\ell^1(I)$.
- `Papers.arxiv_2609_13906.botCoord`, `Papers.arxiv_2609_13906.botDomain`,
  `Papers.arxiv_2609_13906.botL1`, `Papers.arxiv_2609_13906.botFunctional`,
  `Papers.arxiv_2609_13906.botOperator`: the explicit operator $A$ and its domain $D$.
- `Papers.arxiv_2609_13906.examplePoint`, `Papers.arxiv_2609_13906.halfSpaceC`: test points
  parameterized by first coordinate $x_{0,1}$ and the half-space $\{x \in X : x_{0,1} \ge -1\}$.

## Source correspondence

- `path_fpv_note20260912.tex` (`arXiv:2609.13906`):
  - Section 2, `\eqref{eq:domain}`: `Index`, `SpaceX`, `DualL1`, `botDomain`.
  - Section 2, `\eqref{eq:operator}`: `botCoord`, `botL1`, `botFunctional`, `botOperator`.
  - Section 3, `\eqref{eq:examples}`: `examplePoint`.
  - Section 7, `\label{cor:sum}`: `halfSpaceC`.

## Formalization Notes

None in the definitions of Section 2; see `README.md#formalization-notes` for a coefficient
typo in Section 6 (`\eqref{eq:missing-midpoint}`).
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2609_13906

/-! ### Index Set and Banach Spaces -/

/-- The countable index set $I = \mathbb{N}_0 \times \mathbb{N}$, where `(b, j)` represents
block $b \ge 0$ and 1-based within-block index $j + 1 \ge 1$. -/
abbrev Index := ℕ × ℕ

/-- The real Banach space $X = c_0(I)$ of real families vanishing at infinity on $I$. -/
abbrev SpaceX := C₀(Index, ℝ)

/-- The real Banach space $\ell^1(I)$ of absolutely summable real families on $I$. -/
abbrev DualL1 := lp (fun _ : Index ↦ ℝ) 1

/-- The standard unit coordinate vector $e_{b, j+1} \in c_0(I)$. -/
noncomputable def unitVec (b j : ℕ) : SpaceX :=
  ZeroAtInftyContinuousMap.single (b, j) 1

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def (b j : ℕ) :
    unitVec b j = ZeroAtInftyContinuousMap.single (b, j) 1 := by rfl

/-- Coordinate evaluation of `unitVec`. -/
@[simp]
theorem unitVec_apply (b j : ℕ) (i : Index) :
    unitVec b j i = if i = (b, j) then 1 else 0 := by
  rw [unitVec_def, ZeroAtInftyContinuousMap.single_apply]

/-- The norm of `unitVec b j` is `1`. -/
@[simp]
theorem norm_unitVec (b j : ℕ) : ‖unitVec b j‖ = 1 := by
  rw [unitVec_def, ZeroAtInftyContinuousMap.norm_single, norm_one]

/-! ### Explicit Operator Coordinates, Domain, and Set-Valued Operator -/

/-- Explicit coordinate formula for $Ax$ at `(b, j)` (representing $(b, j + 1)$ in 1-based
indexing):
- at `(0, 0)`: $x_{0,0} - \mathrm{sgn}(x_{0,0})$,
- at `(0, j)` ($j \ge 1$): $0$,
- at `(b, j)` ($b \ge 1$): $4^b \bigl(x_{b,j} + 2 \sum_{k < j} (-1)^{j-k} x_{b,k}\bigr) +
  \frac{2(-1)^j}{|x_{0,0}|^b}$. -/
noncomputable def botCoord (x : SpaceX) (i : Index) : ℝ :=
  if i.1 = 0 then
    if i.2 = 0 then x (0, 0) - (SignType.sign (x (0, 0)) : ℝ) else 0
  else
    (4 : ℝ) ^ i.1 *
      (x i + 2 * ∑ k ∈ Finset.range i.2, (-1 : ℝ) ^ (i.2 - k) * x (i.1, k)) +
    2 * (-1 : ℝ) ^ i.2 / |x (0, 0)| ^ i.1

/-- Definitional unfolding of `botCoord`. -/
theorem botCoord_def (x : SpaceX) (i : Index) :
    botCoord x i =
      if i.1 = 0 then
        if i.2 = 0 then x (0, 0) - (SignType.sign (x (0, 0)) : ℝ) else 0
      else
        (4 : ℝ) ^ i.1 *
          (x i + 2 * ∑ k ∈ Finset.range i.2, (-1 : ℝ) ^ (i.2 - k) * x (i.1, k)) +
        2 * (-1 : ℝ) ^ i.2 / |x (0, 0)| ^ i.1 := by rfl

/-- Evaluation of `botCoord` at `(0, 0)`. -/
@[simp]
theorem botCoord_zero_zero (x : SpaceX) :
    botCoord x (0, 0) = x (0, 0) - (SignType.sign (x (0, 0)) : ℝ) := by
  simp [botCoord_def]

/-- Evaluation of `botCoord` at `(0, j)` for `j ≠ 0`. -/
@[simp]
theorem botCoord_zero_of_ne_zero (x : SpaceX) {j : ℕ} (hj : j ≠ 0) :
    botCoord x (0, j) = 0 := by
  simp [botCoord_def, hj]

/-- Evaluation of `botCoord` at `(b, j)` for `b ≠ 0`. -/
theorem botCoord_of_ne_zero (x : SpaceX) {b : ℕ} (hb : b ≠ 0) (j : ℕ) :
    botCoord x (b, j) =
      (4 : ℝ) ^ b *
        (x (b, j) + 2 * ∑ k ∈ Finset.range j, (-1 : ℝ) ^ (j - k) * x (b, k)) +
      2 * (-1 : ℝ) ^ j / |x (0, 0)| ^ b := by
  simp [botCoord_def, hb]

/-- The domain $D \subseteq c_0(I)$ of the operator $A$, consisting of $x \in c_0(I)$ with
$|x_{0,0}| > 1$ and summable coordinate output `botCoord x`. -/
def botDomain : Set SpaceX :=
  {x : SpaceX | 1 < |x (0, 0)| ∧ Summable (botCoord x)}

/-- Definitional unfolding of `botDomain`. -/
theorem botDomain_def :
    botDomain = {x : SpaceX | 1 < |x (0, 0)| ∧ Summable (botCoord x)} := by rfl

/-- Membership characterization for `botDomain`. -/
@[simp]
theorem mem_botDomain_iff {x : SpaceX} :
    x ∈ botDomain ↔ 1 < |x (0, 0)| ∧ Summable (botCoord x) := by
  rw [botDomain_def, Set.mem_ofPred_eq]

/-- Absolute-summability characterization for `botDomain`. -/
theorem mem_botDomain_iff_abs {x : SpaceX} :
    x ∈ botDomain ↔ 1 < |x (0, 0)| ∧ Summable (fun i : Index ↦ |botCoord x i|) := by
  rw [mem_botDomain_iff, summable_abs_iff]

/-- The $\ell^1(I)$ output vector of $A$ at $x \in D$. -/
noncomputable def botL1 (x : SpaceX) (hx : x ∈ botDomain) : DualL1 :=
  ⟨botCoord x, memℓp_gen (by
    have hsum := (mem_botDomain_iff.1 hx).2
    simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
      summable_abs_iff.2 hsum)⟩

/-- Coordinate evaluation of `botL1`. -/
@[simp]
theorem botL1_apply (x : SpaceX) (hx : x ∈ botDomain) (i : Index) :
    botL1 x hx i = botCoord x i := by rfl

/-- The continuous linear functional $Ax \in X^*$ at $x \in D$, obtained via the isometric
duality $\ell^1(I) \simeq_{\mathrm{li}} c_0(I)^*$. -/
noncomputable def botFunctional (x : SpaceX) (hx : x ∈ botDomain) : StrongDual ℝ SpaceX :=
  ZeroAtInftyContinuousMap.dualEquiv ℝ Index (botL1 x hx)

/-- Definitional unfolding of `botFunctional`. -/
theorem botFunctional_def (x : SpaceX) (hx : x ∈ botDomain) :
    botFunctional x hx = ZeroAtInftyContinuousMap.dualEquiv ℝ Index (botL1 x hx) := by rfl

/-- Pairing `botFunctional x hx` against $y \in c_0(I)$ expands as the coordinate series. -/
theorem botFunctional_apply (x : SpaceX) (hx : x ∈ botDomain) (y : SpaceX) :
    botFunctional x hx y = ∑' i : Index, botCoord x i * y i := by
  rw [botFunctional_def, ZeroAtInftyContinuousMap.dualEquiv_apply]
  rfl

/-- Evaluating `botFunctional x hx` on `unitVec b j` recovers `botCoord x (b, j)`. -/
@[simp]
theorem botFunctional_unitVec (x : SpaceX) (hx : x ∈ botDomain) (b j : ℕ) :
    botFunctional x hx (unitVec b j) = botCoord x (b, j) := by
  rw [botFunctional_def, unitVec_def, ZeroAtInftyContinuousMap.dualEquiv_apply_single,
    botL1_apply, mul_one]

/-- The inverse isometric duality map on `botFunctional x hx` recovers `botL1 x hx`. -/
@[simp]
theorem dualEquiv_symm_botFunctional (x : SpaceX) (hx : x ∈ botDomain) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm (botFunctional x hx) = botL1 x hx := by
  rw [botFunctional_def, LinearIsometryEquiv.symm_apply_apply]

/-- The dual norm of `botFunctional x hx` equals $\sum_{i \in I} |(Ax)_i|$. -/
theorem norm_botFunctional_eq_tsum (x : SpaceX) (hx : x ∈ botDomain) :
    ‖botFunctional x hx‖ = ∑' i : Index, |botCoord x i| := by
  rw [ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one]
  refine tsum_congr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  congr 1
  exact botFunctional_unitVec x hx i.1 i.2

/-- The set-valued monotone operator $A : X \rightrightarrows X^*$ defined by $Ax = \{Ax\}$ for
$x \in D$ and $Ax = \varnothing$ for $x \notin D$. -/
noncomputable def botOperator (x : SpaceX) : Set (StrongDual ℝ SpaceX) := by
  classical
  exact if hx : x ∈ botDomain then {botFunctional x hx} else ∅

/-- Definitional unfolding of `botOperator`. -/
theorem botOperator_def (x : SpaceX) [Decidable (x ∈ botDomain)] :
    botOperator x = if hx : x ∈ botDomain then {botFunctional x hx} else ∅ := by
  unfold botOperator
  congr 1

/-- Membership characterization for `botOperator`. -/
@[simp]
theorem mem_botOperator_iff {x : SpaceX} {p : StrongDual ℝ SpaceX} :
    p ∈ botOperator x ↔ ∃ hx : x ∈ botDomain, p = botFunctional x hx := by
  classical
  rw [botOperator_def]
  split_ifs with hx
  · simp [hx]
  · simp [hx]

/-- Value of `botOperator` on `botDomain`. -/
theorem botOperator_eq_singleton {x : SpaceX} (hx : x ∈ botDomain) :
    botOperator x = {botFunctional x hx} := by
  ext p
  simp only [mem_botOperator_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hx, hp⟩⟩

/-- Value of `botOperator` outside `botDomain`. -/
theorem botOperator_eq_empty_of_notMem {x : SpaceX} (hx : x ∉ botDomain) :
    botOperator x = ∅ := by
  ext p
  simp only [mem_botOperator_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro hmem
  exact absurd hmem hx

/-- The effective domain of `botOperator` is `botDomain`. -/
@[simp]
theorem effectiveDomain_botOperator :
    MonotoneOperator.effectiveDomain botOperator = botDomain := by
  ext x
  rw [MonotoneOperator.mem_effectiveDomain_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ (mem_botOperator_iff.1 hp).1,
    fun hx ↦ ⟨botFunctional x hx, mem_botOperator_iff.2 ⟨hx, rfl⟩⟩⟩

/-! ### Duality Pairing Helper -/

/-- Evaluation of any functional $p \in X^*$ on $y \in X$ via its $\ell^1(I)$ representative. -/
theorem strongDual_apply_eq_tsum (p : StrongDual ℝ SpaceX) (y : SpaceX) :
    p y = ∑' i : Index, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i * y i := by
  have h := ZeroAtInftyContinuousMap.dualEquiv_apply
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p) y
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

/-- The duality pairing $(p - q)(y)$ expands as the coordinate series of differences. -/
theorem strongDual_sub_apply_eq_tsum (p q : StrongDual ℝ SpaceX) (y : SpaceX) :
    (p - q) y = ∑' i : Index,
      ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i -
        (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm q i) * y i := by
  rw [sub_apply, strongDual_apply_eq_tsum p y, strongDual_apply_eq_tsum q y]
  have hp : Summable fun i : Index ↦
      (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i * y i := by
    simpa [ZeroAtInftyContinuousMap.dualEquiv_symm_apply] using
      (ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul p y).summable
  have hq : Summable fun i : Index ↦
      (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm q i * y i := by
    simpa [ZeroAtInftyContinuousMap.dualEquiv_symm_apply] using
      (ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul q y).summable
  rw [← hp.tsum_sub hq]
  refine tsum_congr fun i ↦ ?_
  ring

/-- Iterated block-by-block duality pairing $\langle x, p \rangle = \sum_{b \ge 0} \sum_{j \ge 0}
p_{b,j} x_{b,j}$ (`Section 2`). -/
theorem strongDual_apply_eq_tsum_prod (p : StrongDual ℝ SpaceX) (y : SpaceX) :
    p y =
      ∑' b : ℕ, ∑' j : ℕ,
        (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j) * y (b, j) := by
  rw [strongDual_apply_eq_tsum]
  have hp : Summable fun i : Index ↦
      (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i * y i := by
    simpa [ZeroAtInftyContinuousMap.dualEquiv_symm_apply] using
      (ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul p y).summable
  exact hp.tsum_prod

/-- Iterated block-summability characterization of `botDomain` matching `\eqref{eq:domain}`:
$x \in D$ iff $|x_{0,0}| > 1$, every block $b \ge 1$ is absolutely summable, and the block sums
$\sum_{j \ge 0} |(Ax)_{b,j}|$ are summable over $b$. -/
theorem mem_botDomain_iff_iterated {x : SpaceX} :
    x ∈ botDomain ↔
      1 < |x (0, 0)| ∧
        (∀ b : ℕ, 1 ≤ b → Summable fun j : ℕ ↦ |botCoord x (b, j)|) ∧
        Summable fun b : ℕ ↦ ∑' j : ℕ, |botCoord x (b, j)| := by
  rw [mem_botDomain_iff_abs, summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hrow, hcol⟩ ↦ ⟨fun b _ ↦ hrow b, hcol⟩, fun ⟨hrow, hcol⟩ ↦ ⟨fun b ↦ ?_, hcol⟩⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [← summable_nat_add_iff 1]
    have hzero : (fun m : ℕ ↦ |botCoord x (0, m + 1)|) = fun _ ↦ 0 := by
      funext m
      simp [botCoord_zero_of_ne_zero x (Nat.succ_ne_zero m)]
    rw [hzero]
    exact summable_zero
  · exact hrow b hb

/-! ### Explicit Domain Test Points and Half-Space $C$ -/

private noncomputable def exampleRaw (t : ℝ) (i : Index) : ℝ :=
  if i.1 = 0 then
    if i.2 = 0 then t else 0
  else
    if i.2 = 0 then -(1 / (4 * |t|) ^ i.1) else 0

private lemma tendsto_exampleRaw_cofinite {t : ℝ} (ht : 1 < |t|) :
    Tendsto (exampleRaw t) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < 4 * |t| := by linarith
  have hlt : (4 * |t|)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hpow : Tendsto (fun b : ℕ ↦ ((4 * |t|)⁻¹) ^ b) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hpos.le) hlt
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 hpow) ε hε)
  have hfin : ((Finset.Iic (max B 1) ×ˢ ({0} : Finset ℕ) : Finset Index) : Set Index).Finite :=
    Finset.finite_toSet _
  refine Filter.mem_cofinite.2 ?_
  refine hfin.subset fun i hi ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hi
  simp only [Finset.coe_product, Finset.coe_Iic, Finset.coe_singleton, Set.mem_prod,
    Set.mem_Iic, Set.mem_singleton_iff]
  by_cases hb0 : i.1 = 0
  · by_cases hj0 : i.2 = 0
    · exact ⟨by omega, hj0⟩
    · simp only [exampleRaw, hb0, ↓reduceIte, hj0, abs_zero] at hi
      linarith
  · by_cases hj0 : i.2 = 0
    · refine ⟨?_, hj0⟩
      by_contra hgt
      push Not at hgt
      have hb_ge : B ≤ i.1 := le_trans (le_max_left B 1) hgt.le
      have hsmall := hB i.1 hb_ge
      simp only [Real.dist_eq, sub_zero] at hsmall
      rw [abs_of_nonneg (pow_nonneg (inv_nonneg.2 hpos.le) _)] at hsmall
      have hval : |exampleRaw t i| = ((4 * |t|)⁻¹) ^ i.1 := by
        simp only [exampleRaw, hb0, ↓reduceIte, hj0, abs_neg, one_div, inv_pow,
          abs_of_nonneg (inv_nonneg.2 (pow_nonneg hpos.le _))]
      linarith
    · simp only [exampleRaw, hb0, ↓reduceIte, hj0, abs_zero] at hi
      linarith

/-- The explicit point $x(t) \in c_0(I)$ with $x_{0,0} = t$, $x_{b,0} = -(4|t|)^{-b}$ for
$b \ge 1$, and zero elsewhere (for $|t| > 1$, and $0$ otherwise). -/
noncomputable def examplePoint (t : ℝ) : SpaceX := by
  classical
  exact if ht : 1 < |t| then
    ZeroAtInftyContinuousMap.mkOfDiscrete (exampleRaw t) (tendsto_exampleRaw_cofinite ht)
  else
    0

/-- Coordinate evaluation of `examplePoint t` when `1 < |t|`. -/
theorem examplePoint_apply {t : ℝ} (ht : 1 < |t|) (i : Index) :
    examplePoint t i =
      if i.1 = 0 then
        if i.2 = 0 then t else 0
      else
        if i.2 = 0 then -(1 / (4 * |t|) ^ i.1) else 0 := by
  have h : examplePoint t =
      ZeroAtInftyContinuousMap.mkOfDiscrete (exampleRaw t) (tendsto_exampleRaw_cofinite ht) := by
    unfold examplePoint
    split_ifs
    rfl
  rw [h, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
  rfl

/-- First coordinate of `examplePoint t` when `1 < |t|`. -/
@[simp]
theorem examplePoint_zero_zero {t : ℝ} (ht : 1 < |t|) :
    examplePoint t (0, 0) = t := by
  simp [examplePoint_apply ht]

/-- Block-zero higher coordinates of `examplePoint t` vanish when `1 < |t|`. -/
@[simp]
theorem examplePoint_zero_of_ne_zero {t : ℝ} (ht : 1 < |t|) {j : ℕ} (hj : j ≠ 0) :
    examplePoint t (0, j) = 0 := by
  simp [examplePoint_apply ht, hj]

/-- Leading block coordinates of `examplePoint t` for `b ≠ 0` when `1 < |t|`. -/
@[simp]
theorem examplePoint_of_ne_zero_zero {t : ℝ} (ht : 1 < |t|) {b : ℕ} (hb : b ≠ 0) :
    examplePoint t (b, 0) = -(1 / (4 * |t|) ^ b) := by
  simp [examplePoint_apply ht, hb]

/-- Higher within-block coordinates of `examplePoint t` vanish for `b ≠ 0, j ≠ 0`. -/
@[simp]
theorem examplePoint_of_ne_zero_of_ne_zero {t : ℝ} (ht : 1 < |t|) {b : ℕ} (hb : b ≠ 0)
    {j : ℕ} (hj : j ≠ 0) :
    examplePoint t (b, j) = 0 := by
  simp [examplePoint_apply ht, hb, hj]

/-- The closed half-space $C = \{x \in c_0(I) : x_{0,0} \ge -1\}$. -/
def halfSpaceC : Set SpaceX :=
  {x : SpaceX | -1 ≤ x (0, 0)}

/-- Definitional unfolding of `halfSpaceC`. -/
theorem halfSpaceC_def :
    halfSpaceC = {x : SpaceX | -1 ≤ x (0, 0)} := by rfl

/-- Membership characterization for `halfSpaceC`. -/
@[simp]
theorem mem_halfSpaceC_iff {x : SpaceX} :
    x ∈ halfSpaceC ↔ -1 ≤ x (0, 0) := by
  rw [halfSpaceC_def, Set.mem_ofPred_eq]

end Papers.arxiv_2609_13906
