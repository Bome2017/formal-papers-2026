module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# One-Dimensional Long-Range Percolation: Model, Ordering, and Lower Bounds

This module defines the one-dimensional independent long-range bond percolation model on
$\mathbb{Z}$, both unoriented and oriented, and establishes the monotonicity, threshold ordering,
and first-moment lower bounds.

## Main declarations

- `Papers.arxiv_2610_11872.LRBond`, `Papers.arxiv_2610_11872.mkBond`,
  `Papers.arxiv_2610_11872.lrProb`, `Papers.arxiv_2610_11872.lrUnitProb`,
  `Papers.arxiv_2610_11872.lrEdgeParam`, `Papers.arxiv_2610_11872.lrMeasure`: canonical
  unordered bond index $\{x, y\} \subseteq \mathbb{Z}$, connection probability
  $p_r = C / r^{1 + \sigma}$, and product Bernoulli measure on `LRBond → Bool`.
- `Papers.arxiv_2610_11872.bondOpen`, `Papers.arxiv_2610_11872.lrOpenGraph`,
  `Papers.arxiv_2610_11872.cluster`, `Papers.arxiv_2610_11872.MonotonePath`,
  `Papers.arxiv_2610_11872.pathPos`, `Papers.arxiv_2610_11872.pathBond`,
  `Papers.arxiv_2610_11872.isOpenMonotonePath`, `Papers.arxiv_2610_11872.forwardCluster`:
  open bond predicate, open subgraph on $\mathbb{Z}$, unoriented cluster, monotone open paths, and
  forward cluster.
- `Papers.arxiv_2610_11872.theta`, `Papers.arxiv_2610_11872.thetaOriented`,
  `Papers.arxiv_2610_11872.critC`, `Papers.arxiv_2610_11872.critCOriented`: percolation
  probabilities and critical thresholds.
- `Papers.arxiv_2610_11872.critC_le_critCOriented`,
  `Papers.arxiv_2610_11872.critCOriented_le_one`,
  `Papers.arxiv_2610_11872.critCOriented_ge_inv_zeta`,
  `Papers.arxiv_2610_11872.critC_ge_inv_two_mul_zeta`: threshold ordering and first-moment
  lower bounds.

## Source correspondence

- `lr_upper_bound_arxiv.tex` (§2.1):
  `LRBond`, `lrProb`, `lrUnitProb`, `lrEdgeParam`, `lrMeasure`, `bondOpen`, `lrOpenGraph`,
  `cluster`, `MonotonePath`, `pathPos`, `isOpenMonotonePath`, `forwardCluster`, `theta`,
  `thetaOriented`, `critC`, `critCOriented`.
- `\label{eq:order}`: `thetaOriented_le_theta`, `theta_mono`, `thetaOriented_mono`,
  `critC_le_critCOriented`, `critCOriented_le_one`.
- `\label{prop:lower}`: `thetaOriented_eq_zero_of_mul_zeta_lt_one`,
  `critCOriented_ge_inv_zeta`, `theta_eq_zero_of_two_mul_zeta_lt_one`,
  `critC_ge_inv_two_mul_zeta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11872

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Canonical bond index, connection probabilities, and product measure -/

section BondAndMeasure

/-- Canonical unordered bond $\{x, y\}$ on $\mathbb{Z}$, represented as an ordered pair
$(x, y) \in \mathbb{Z} \times \mathbb{Z}$ with $x < y$. -/
abbrev LRBond := {p : ℤ × ℤ // p.1 < p.2}

/-- Positive integer distance $y - x$ between the endpoints of a canonical bond $e = (x, y)$. -/
def lrBondLen (e : LRBond) : ℕ+ :=
  ⟨(e.1.2 - e.1.1).toNat, Int.lt_toNat.mpr (by simp [e.2])⟩

/-- Definitional expansion of `lrBondLen`. -/
theorem lrBondLen_def (e : LRBond) :
    lrBondLen e = ⟨(e.1.2 - e.1.1).toNat, Int.lt_toNat.mpr (by simp [e.2])⟩ := rfl

/-- Integer value of the bond length `lrBondLen e` equals $e.1.2 - e.1.1$. -/
@[simp, grind =]
theorem lrBondLen_coe (e : LRBond) : ((lrBondLen e : ℕ) : ℤ) = e.1.2 - e.1.1 := by
  have hpos : 0 ≤ e.1.2 - e.1.1 := sub_nonneg.mpr e.2.le
  simp [lrBondLen, Int.toNat_of_nonneg hpos]

/-- Real value of the bond length `lrBondLen e` equals `((e.1.2 - e.1.1 : ℤ) : ℝ)`. -/
theorem lrBondLen_coe_real (e : LRBond) :
    ((lrBondLen e : ℕ) : ℝ) = ((e.1.2 - e.1.1 : ℤ) : ℝ) := by
  exact_mod_cast lrBondLen_coe e

/-- Canonical unordered bond $\{x, y\}$ formed from distinct integers $x \ne y$ as
$(\min x y, \max x y)$. -/
def mkBond (x y : ℤ) (h : x ≠ y) : LRBond :=
  ⟨(min x y, max x y), min_lt_max.mpr h⟩

/-- Definitional expansion of `mkBond`. -/
theorem mkBond_def (x y : ℤ) (h : x ≠ y) :
    mkBond x y h = ⟨(min x y, max x y), min_lt_max.mpr h⟩ := rfl

/-- Symmetry of `mkBond` in its two endpoints. -/
theorem mkBond_comm (x y : ℤ) (h : x ≠ y) : mkBond y x h.symm = mkBond x y h := by
  ext <;> simp [mkBond, min_comm, max_comm]

/-- Evaluation of `mkBond x y` when $x < y$. -/
@[simp, grind =]
theorem mkBond_of_lt {x y : ℤ} (h : x < y) : mkBond x y h.ne = ⟨(x, y), h⟩ := by
  ext <;> simp [mkBond, h.le]

/-- Evaluation of `mkBond x y` when $y < x$. -/
@[simp, grind =]
theorem mkBond_of_gt {x y : ℤ} (h : y < x) : mkBond x y h.ne' = ⟨(y, x), h⟩ := by
  ext <;> simp [mkBond, h.le]

/-- A canonical bond equals `mkBond` applied to its own endpoints. -/
@[simp]
theorem mkBond_endpoints (e : LRBond) : mkBond e.1.1 e.1.2 e.2.ne = e :=
  mkBond_of_lt e.2

/-- Two canonical bonds formed by `mkBond` coincide iff they have the same unordered endpoints. -/
theorem mkBond_eq_iff {x y u v : ℤ} (h₁ : x ≠ y) (h₂ : u ≠ v) :
    mkBond x y h₁ = mkBond u v h₂ ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · simp only [mkBond_of_lt hxy, mkBond_of_lt huv, Subtype.mk.injEq, Prod.mk.injEq]
      omega
    · exact absurd rfl h₂
    · simp only [mkBond_of_lt hxy, mkBond_of_gt hvu, Subtype.mk.injEq, Prod.mk.injEq]
      omega
  · exact absurd rfl h₁
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · simp only [mkBond_of_gt hyx, mkBond_of_lt huv, Subtype.mk.injEq, Prod.mk.injEq]
      omega
    · exact absurd rfl h₂
    · simp only [mkBond_of_gt hyx, mkBond_of_gt hvu, Subtype.mk.injEq, Prod.mk.injEq]
      omega

/-- Integer length of `mkBond x y h` equals $|y - x|$. -/
theorem lrBondLen_mkBond_int (x y : ℤ) (h : x ≠ y) :
    ((lrBondLen (mkBond x y h) : ℕ) : ℤ) = |y - x| := by
  simp only [lrBondLen_coe, mkBond_def]
  rcases le_total x y with hxy | hyx
  · simp [hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · simp [hyx, abs_of_nonpos (sub_nonpos.mpr hyx)]

/-- Natural-number length of `mkBond x y h` equals $(y - x).\mathrm{natAbs}$. -/
@[simp]
theorem lrBondLen_mkBond (x y : ℤ) (h : x ≠ y) :
    (lrBondLen (mkBond x y h) : ℕ) = (y - x).natAbs := by
  rw [← Int.natCast_inj, lrBondLen_mkBond_int x y h, Int.natCast_natAbs]

/-- Long-range bond connection probability $p_r = C / r^{1 + \sigma}$ for step length
$r \in \mathbb{N}^+$. -/
noncomputable def lrProb (σ C : ℝ) (r : ℕ+) : ℝ :=
  C / (r : ℝ) ^ (1 + σ)

/-- Definitional expansion of `lrProb`. -/
theorem lrProb_def (σ C : ℝ) (r : ℕ+) :
    lrProb σ C r = C / (r : ℝ) ^ (1 + σ) := rfl

/-- At distance $r = 1$, the connection probability equals $C$. -/
@[simp]
theorem lrProb_one (σ C : ℝ) : lrProb σ C 1 = C := by
  simp [lrProb]

/-- For $C \ge 0$, `lrProb σ C r` is nonnegative. -/
theorem lrProb_nonneg {σ C : ℝ} (hC0 : 0 ≤ C) (r : ℕ+) : 0 ≤ lrProb σ C r := by
  rw [lrProb_def]
  exact div_nonneg hC0 (Real.rpow_nonneg (by positivity) _)

/-- For $\sigma \ge 0$ and $C \ge 0$, `lrProb σ C r ≤ C`. -/
theorem lrProb_le_self {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (r : ℕ+) :
    lrProb σ C r ≤ C := by
  rw [lrProb_def]
  have hr : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr r.pos
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (1 + σ) := Real.one_le_rpow hr (by linarith)
  exact div_le_self hC0 hpow

/-- For $\sigma \ge 0$ and $0 \le C \le 1$, `lrProb σ C r ≤ 1`. -/
theorem lrProb_le_one {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (r : ℕ+) :
    lrProb σ C r ≤ 1 :=
  (lrProb_le_self hσ hC0 r).trans hC1

/-- Monotonicity of `lrProb σ C r` in $C$. -/
theorem lrProb_mono_right {σ C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (r : ℕ+) :
    lrProb σ C₁ r ≤ lrProb σ C₂ r := by
  rw [lrProb_def, lrProb_def]
  exact div_le_div_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)

/-- Clamped `unitInterval`-valued long-range bond probability $\max(0, \min(1, p_r))$. -/
noncomputable def lrUnitProb (σ C : ℝ) (r : ℕ+) : unitInterval :=
  ⟨max 0 (min 1 (lrProb σ C r)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional expansion of `lrUnitProb`. -/
theorem lrUnitProb_def (σ C : ℝ) (r : ℕ+) :
    (lrUnitProb σ C r : ℝ) = max 0 (min 1 (lrProb σ C r)) := rfl

/-- Inside the valid parameter regime $\sigma \ge 0$ and $0 \le C \le 1$, the coercion of
`lrUnitProb σ C r` agrees with `lrProb σ C r`. -/
theorem lrUnitProb_coe {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (r : ℕ+) :
    (lrUnitProb σ C r : ℝ) = lrProb σ C r := by
  rw [lrUnitProb_def, min_eq_right (lrProb_le_one hσ hC0 hC1 r),
    max_eq_right (lrProb_nonneg hC0 r)]

/-- Monotonicity of `lrUnitProb σ C r` in $C$. -/
theorem lrUnitProb_mono {σ C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) (r : ℕ+) :
    lrUnitProb σ C₁ r ≤ lrUnitProb σ C₂ r := by
  change (lrUnitProb σ C₁ r : ℝ) ≤ (lrUnitProb σ C₂ r : ℝ)
  rw [lrUnitProb_def, lrUnitProb_def]
  exact max_le_max_left 0 (min_le_min_left 1 (lrProb_mono_right hC r))

/-- At $C = 1$ and nearest-neighbor distance $r = 1$, `lrUnitProb σ 1 1 = 1`. -/
@[simp]
theorem lrUnitProb_one_one (σ : ℝ) : lrUnitProb σ 1 1 = 1 := by
  ext
  simp [lrUnitProb_def]

/-- At $C = 0$, `lrUnitProb σ 0 r = 0` for all $\sigma$ and $r$. -/
@[simp]
theorem lrUnitProb_zero (σ : ℝ) (r : ℕ+) : lrUnitProb σ 0 r = 0 := by
  ext
  simp [lrUnitProb_def, lrProb]

/-- `unitInterval`-valued edge probability profile on `LRBond` in the regime $\sigma > 0$,
$0 \le C \le 1$. -/
noncomputable def lrEdgeParam (σ C : ℝ) (hσ : 0 < σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (e : LRBond) : unitInterval :=
  ⟨lrProb σ C (lrBondLen e),
    lrProb_nonneg hC0 (lrBondLen e),
    lrProb_le_one hσ.le hC0 hC1 (lrBondLen e)⟩

/-- Definitional expansion of `lrEdgeParam`. -/
theorem lrEdgeParam_def (σ C : ℝ) (hσ : 0 < σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (e : LRBond) :
    (lrEdgeParam σ C hσ hC0 hC1 e : ℝ) = lrProb σ C (lrBondLen e) := rfl

/-- Coercion of `lrEdgeParam` to $\mathbb{R}$ equals `lrProb σ C (lrBondLen e)`. -/
@[simp]
theorem coe_lrEdgeParam (σ C : ℝ) (hσ : 0 < σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (e : LRBond) :
    (lrEdgeParam σ C hσ hC0 hC1 e : ℝ) = lrProb σ C (lrBondLen e) := rfl

/-- `lrEdgeParam` coincides with `lrUnitProb` on `LRBond` inside the valid parameter range. -/
theorem lrEdgeParam_eq_lrUnitProb (σ C : ℝ) (hσ : 0 < σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (e : LRBond) :
    lrEdgeParam σ C hσ hC0 hC1 e = lrUnitProb σ C (lrBondLen e) := by
  ext
  rw [coe_lrEdgeParam, lrUnitProb_coe hσ.le hC0 hC1]

/-- Product Bernoulli bond percolation measure on `LRBond → Bool` with parameters `lrUnitProb`. -/
noncomputable def lrMeasure (σ C : ℝ) : Measure (LRBond → Bool) :=
  ProbabilityTheory.bernoulliProdMeasure (fun e ↦ lrUnitProb σ C (lrBondLen e))

/-- Definitional expansion of `lrMeasure`. -/
theorem lrMeasure_def (σ C : ℝ) :
    lrMeasure σ C =
      ProbabilityTheory.bernoulliProdMeasure (fun e ↦ lrUnitProb σ C (lrBondLen e)) := rfl

/-- For every $\sigma, C \in \mathbb{R}$, `lrMeasure σ C` is a probability measure. -/
instance instIsProbabilityMeasureLRMeasure (σ C : ℝ) :
    IsProbabilityMeasure (lrMeasure σ C) := by
  rw [lrMeasure_def]
  infer_instance

/-- Bond openness predicate on $\mathbb{Z} \times \mathbb{Z}$: $\{x, y\}$ is open in $\omega$ iff
$x \ne y$ and $\omega(\mathrm{mkBond}\,x\,y) = \mathrm{true}$. -/
def bondOpen (ω : LRBond → Bool) (x y : ℤ) : Prop :=
  ∃ h : x ≠ y, ω (mkBond x y h) = true

/-- Definitional expansion of `bondOpen`. -/
theorem bondOpen_def (ω : LRBond → Bool) (x y : ℤ) :
    bondOpen ω x y ↔ ∃ h : x ≠ y, ω (mkBond x y h) = true := Iff.rfl

/-- Decidability of `bondOpen`. -/
instance instDecidableBondOpen (ω : LRBond → Bool) (x y : ℤ) : Decidable (bondOpen ω x y) :=
  if h : x = y then isFalse (fun ⟨hne, _⟩ ↦ hne h)
  else decidable_of_iff (ω (mkBond x y h) = true) ⟨fun hω ↦ ⟨h, hω⟩, fun ⟨_, hω⟩ ↦ hω⟩

/-- Symmetry of `bondOpen`. -/
theorem bondOpen_symm {ω : LRBond → Bool} {x y : ℤ} (h : bondOpen ω x y) : bondOpen ω y x :=
  let ⟨hne, hω⟩ := h
  ⟨hne.symm, by rwa [mkBond_comm]⟩

/-- Commutativity of `bondOpen`. -/
theorem bondOpen_comm (ω : LRBond → Bool) (x y : ℤ) : bondOpen ω x y ↔ bondOpen ω y x :=
  ⟨bondOpen_symm, bondOpen_symm⟩

/-- No site has an open self-loop. -/
@[simp]
theorem bondOpen_self (ω : LRBond → Bool) (x : ℤ) : ¬bondOpen ω x x :=
  fun ⟨hne, _⟩ ↦ hne rfl

/-- Evaluation of `bondOpen ω x y` when $x < y$. -/
@[simp, grind =]
theorem bondOpen_of_lt {ω : LRBond → Bool} {x y : ℤ} (h : x < y) :
    bondOpen ω x y ↔ ω ⟨(x, y), h⟩ = true := by
  simp [bondOpen_def, h.ne, mkBond_of_lt h]

/-- Evaluation of `bondOpen ω x y` when $y < x$. -/
@[simp, grind =]
theorem bondOpen_of_gt {ω : LRBond → Bool} {x y : ℤ} (h : y < x) :
    bondOpen ω x y ↔ ω ⟨(y, x), h⟩ = true := by
  simp [bondOpen_def, h.ne', mkBond_of_gt h]

/-- Characterization of `bondOpen ω x y` given $x \ne y$. -/
theorem bondOpen_iff_mem (ω : LRBond → Bool) {x y : ℤ} (h : x ≠ y) :
    bondOpen ω x y ↔ ω (mkBond x y h) = true :=
  ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨h, hω⟩⟩

/-- `bondOpen` is monotone in the bond configuration $\omega$. -/
theorem bondOpen_mono {ω₁ ω₂ : LRBond → Bool} (h : ω₁ ≤ ω₂) {x y : ℤ} :
    bondOpen ω₁ x y → bondOpen ω₂ x y
  | ⟨hne, hω⟩ => ⟨hne, Bool.le_iff_imp.mp (h _) hω⟩

/-- For any two integers $x, y$, the event that $\{x, y\}$ is open is measurable. -/
theorem measurableSet_bondOpen (x y : ℤ) :
    MeasurableSet {ω : LRBond → Bool | bondOpen ω x y} := by
  by_cases hxy : x = y
  · subst hxy
    simp
  · have heq : {ω : LRBond → Bool | bondOpen ω x y} =
        (fun ω : LRBond → Bool ↦ ω (mkBond x y hxy)) ⁻¹' {true} := by
      ext ω
      simp [bondOpen_iff_mem ω hxy]
    rw [heq]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply (mkBond x y hxy))

/-- Extended-real probability that $\{x, y\}$ is open under `lrMeasure σ C`. -/
theorem lrMeasure_bondOpen_ennreal {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {x y : ℤ} {r : ℕ+} (hr : (r : ℤ) = |y - x|) :
    lrMeasure σ C {ω | bondOpen ω x y} = ENNReal.ofReal (lrProb σ C r) := by
  have hxy : x ≠ y := by
    intro h
    subst h
    simp only [sub_self, abs_zero] at hr
    exact absurd hr.symm (by positivity)
  have hset : {ω : LRBond → Bool | bondOpen ω x y} =
      {ω : LRBond → Bool | ω (mkBond x y hxy) = true} := by
    ext ω
    exact bondOpen_iff_mem ω hxy
  have hlen : lrBondLen (mkBond x y hxy) = r := by
    apply PNat.eq
    rw [← Int.natCast_inj, lrBondLen_mkBond_int x y hxy, ← hr]
  rw [hset, lrMeasure_def, bernoulliProdMeasure_eval_true, hlen,
    ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, lrUnitProb_coe hσ hC0 hC1]

/-- Real probability that $\{x, y\}$ is open under `lrMeasure σ C` at distance $r = |y - x|$. -/
theorem lrMeasure_bondOpen {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {x y : ℤ} {r : ℕ+} (hr : (r : ℤ) = |y - x|) :
    (lrMeasure σ C).real {ω | bondOpen ω x y} = lrProb σ C r := by
  rw [measureReal_def, lrMeasure_bondOpen_ennreal hσ hC0 hC1 hr,
    ENNReal.toReal_ofReal (lrProb_nonneg hC0 r)]

/-- Factorization of the `lrMeasure` probability that all bonds in an injective $n$-tuple are
open. -/
theorem lrMeasure_forall_bond_open (σ C : ℝ) {n : ℕ} (b : Fin n → LRBond)
    (hb : Function.Injective b) :
    lrMeasure σ C {ω | ∀ k : Fin n, ω (b k) = true} =
      ∏ k : Fin n, ENNReal.ofReal (lrUnitProb σ C (lrBondLen (b k)) : ℝ) := by
  classical
  let S : Finset LRBond := Finset.univ.image b
  have hset : {ω : LRBond → Bool | ∀ k : Fin n, ω (b k) = true} =
      ⋂ e ∈ S, (fun ω : LRBond → Bool ↦ ω e) ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp [S]
  rw [hset, lrMeasure_def]
  have hind := (iIndepFun_eval_bernoulliProdMeasure
    (fun e ↦ lrUnitProb σ C (lrBondLen e))).measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ ({true} : Set Bool)) (fun _ _ ↦ measurableSet_singleton true)
  rw [hind, Finset.prod_image (fun k _ k' _ h ↦ hb h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hev : (fun ω : LRBond → Bool ↦ ω (b k)) ⁻¹' ({true} : Set Bool) =
      {ω : LRBond → Bool | ω (b k) = true} := rfl
  rw [hev, bernoulliProdMeasure_eval_true, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]

end BondAndMeasure

/-! ### Open graph, paths, clusters, percolation probabilities, and critical thresholds -/

section GraphClustersAndThresholds

/-- Open simple graph on $\mathbb{Z}$ associated with bond configuration $\omega$. -/
def lrOpenGraph (ω : LRBond → Bool) : SimpleGraph ℤ where
  Adj x y := bondOpen ω x y
  symm := ⟨fun _ _ h ↦ bondOpen_symm h⟩
  loopless := ⟨fun x h ↦ bondOpen_self ω x h⟩

/-- Definitional expansion of `lrOpenGraph`. -/
theorem lrOpenGraph_def (ω : LRBond → Bool) :
    lrOpenGraph ω =
      ⟨fun x y ↦ bondOpen ω x y, ⟨fun _ _ h ↦ bondOpen_symm h⟩, ⟨fun x ↦ bondOpen_self ω x⟩⟩ :=
  rfl

/-- Adjacency characterization in `lrOpenGraph ω`. -/
@[simp, grind =]
theorem lrOpenGraph_adj (ω : LRBond → Bool) (x y : ℤ) :
    (lrOpenGraph ω).Adj x y ↔ bondOpen ω x y := Iff.rfl

/-- `lrOpenGraph` is monotone in $\omega$. -/
theorem lrOpenGraph_mono : Monotone lrOpenGraph :=
  fun _ _ h _ _ ↦ bondOpen_mono h

/-- Open unoriented cluster $C_\omega(x)$ of site $x \in \mathbb{Z}$. -/
def cluster (ω : LRBond → Bool) (x : ℤ) : Set ℤ :=
  {y : ℤ | (lrOpenGraph ω).Reachable x y}

/-- Definitional expansion of `cluster`. -/
theorem cluster_def (ω : LRBond → Bool) (x : ℤ) :
    cluster ω x = {y : ℤ | (lrOpenGraph ω).Reachable x y} := rfl

/-- Membership characterization for `cluster ω x`. -/
@[simp, grind =]
theorem mem_cluster (ω : LRBond → Bool) (x y : ℤ) :
    y ∈ cluster ω x ↔ (lrOpenGraph ω).Reachable x y := Iff.rfl

/-- Every site lies in its own open cluster. -/
theorem self_mem_cluster (ω : LRBond → Bool) (x : ℤ) : x ∈ cluster ω x :=
  Reachable.refl x

/-- Open clusters grow monotonically with $\omega$. -/
theorem cluster_mono (x : ℤ) : Monotone (fun ω ↦ cluster ω x) :=
  fun _ _ h _ hy ↦ Reachable.mono (lrOpenGraph_mono h) hy

/-- Step-length sequence representing a monotone path of $n$ positive steps on $\mathbb{Z}$. -/
abbrev MonotonePath (n : ℕ) := Fin n → ℕ+

/-- Site $x_k = x + \sum_{i < k} r_i$ visited at step $k \in \mathrm{Fin}\,(n + 1)$ along a
monotone path starting at $x$ with step lengths $r : \mathrm{Fin}\,n \to \mathbb{N}^+$. -/
def pathPos (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin (n + 1)) : ℤ :=
  x + ∑ i : Fin k.1, (r (Fin.castLE (Nat.le_of_lt_succ k.2) i) : ℤ)

/-- Definitional expansion of `pathPos`. -/
theorem pathPos_def (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin (n + 1)) :
    pathPos x r k = x + ∑ i : Fin k.1, (r (Fin.castLE (Nat.le_of_lt_succ k.2) i) : ℤ) := rfl

/-- A monotone path from $x$ starts at $x$ at step $0$. -/
@[simp, grind =]
theorem pathPos_zero (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) : pathPos x r 0 = x := by
  change x + ∑ i : Fin 0, _ = x
  simp

/-- Step recurrence $x_{k+1} = x_k + r_k$ for a monotone path. -/
theorem pathPos_succ (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    pathPos x r k.succ = pathPos x r k.castSucc + (r k : ℤ) := by
  change x + ∑ i : Fin (k.1 + 1), (r (Fin.castLE (Nat.le_of_lt_succ k.succ.2) i) : ℤ) =
    (x + ∑ i : Fin k.1, (r (Fin.castLE (Nat.le_of_lt_succ k.castSucc.2) i) : ℤ)) + (r k : ℤ)
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castLE]
  ring

/-- Endpoint of a monotone path of length $n$ starting at $x$. -/
theorem pathPos_last (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    pathPos x r (Fin.last n) = x + ∑ i : Fin n, (r i : ℤ) := by
  rw [pathPos_def]
  congr 1

/-- Each step of a monotone path strictly increases position. -/
theorem pathPos_castSucc_lt_succ (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    pathPos x r k.castSucc < pathPos x r k.succ := by
  rw [pathPos_succ]
  have hr : (0 : ℤ) < (r k : ℤ) := by exact_mod_cast (r k).pos
  linarith

/-- Positions along a monotone path are strictly increasing. -/
theorem pathPos_strictMono (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    StrictMono (pathPos x r) := by
  intro a b hab
  have hnat : ∀ d : ℕ, ∀ (a b : Fin (n + 1)), b.1 = a.1 + d → a < b →
      pathPos x r a < pathPos x r b := by
    intro d
    induction d with
    | zero =>
      intro a b h0 hab'
      omega
    | succ d ih =>
      intro a b hsucc hab'
      have hk : b.1 - 1 < n := by omega
      let k : Fin n := ⟨b.1 - 1, hk⟩
      have hk_succ : k.succ = b := by ext; simp [k]; omega
      have ha_le : a ≤ k.castSucc := by
        change a.1 ≤ k.1
        simp [k]
        omega
      have hstep : pathPos x r k.castSucc < pathPos x r b := by
        rw [← hk_succ]
        exact pathPos_castSucc_lt_succ x r k
      rcases ha_le.lt_or_eq with hlt | rfl
      · exact (ih a k.castSucc (by simp [k]; omega) hlt).trans hstep
      · exact hstep
  exact hnat (b.1 - a.1) a b (by omega) hab

/-- Restricting a monotone path to a prefix of length $m \le n$ agrees on positions $\le m$. -/
theorem pathPos_castLE (x : ℤ) {m n : ℕ} (hmn : m ≤ n) (r : Fin n → ℕ+)
    (j : Fin (m + 1)) :
    pathPos x (fun i : Fin m ↦ r (Fin.castLE hmn i)) j =
      pathPos x r (Fin.castLE (Nat.succ_le_succ hmn) j) := by
  rw [pathPos_def, pathPos_def]
  congr 1

/-- Canonical bond traversed at step $k \in \mathrm{Fin}\,n$ along a monotone path. -/
def pathBond (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) : LRBond :=
  ⟨(pathPos x r k.castSucc, pathPos x r k.succ), pathPos_castSucc_lt_succ x r k⟩

/-- Definitional expansion of `pathBond`. -/
theorem pathBond_def (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    pathBond x r k =
      ⟨(pathPos x r k.castSucc, pathPos x r k.succ), pathPos_castSucc_lt_succ x r k⟩ := rfl

/-- The bond length of `pathBond x r k` equals the step length `r k`. -/
@[simp, grind =]
theorem lrBondLen_pathBond (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) (k : Fin n) :
    lrBondLen (pathBond x r k) = r k := by
  apply PNat.eq
  rw [← Int.natCast_inj, lrBondLen_coe]
  change pathPos x r k.succ - pathPos x r k.castSucc = (r k : ℤ)
  rw [pathPos_succ]
  omega

/-- Distinct steps of a monotone path traverse distinct canonical bonds. -/
theorem injective_pathBond (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    Function.Injective (pathBond x r) := by
  intro j k hjk
  have hfst : pathPos x r j.castSucc = pathPos x r k.castSucc := by
    have := congrArg (fun e : LRBond ↦ e.1.1) hjk
    simpa [pathBond_def] using this
  have hcast := (pathPos_strictMono x r).injective hfst
  exact Fin.ext (by simpa using congrArg Fin.val hcast)

/-- Predicate that a monotone path $r : \mathrm{Fin}\,n \to \mathbb{N}^+$ starting at $x$ is
open in configuration $\omega$. -/
def isOpenMonotonePath (ω : LRBond → Bool) (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) : Prop :=
  ∀ k : Fin n, bondOpen ω (pathPos x r k.castSucc) (pathPos x r k.succ)

/-- Definitional expansion of `isOpenMonotonePath`. -/
theorem isOpenMonotonePath_def (ω : LRBond → Bool) (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    isOpenMonotonePath ω x r ↔
      ∀ k : Fin n, bondOpen ω (pathPos x r k.castSucc) (pathPos x r k.succ) := Iff.rfl

/-- Characterization of `isOpenMonotonePath` in terms of `pathBond`. -/
theorem isOpenMonotonePath_iff_forall_pathBond (ω : LRBond → Bool) (x : ℤ) {n : ℕ}
    (r : Fin n → ℕ+) :
    isOpenMonotonePath ω x r ↔ ∀ k : Fin n, ω (pathBond x r k) = true := by
  refine forall_congr' fun k ↦ ?_
  rw [bondOpen_of_lt (pathPos_castSucc_lt_succ x r k)]
  rfl

/-- `isOpenMonotonePath` is monotone in $\omega$. -/
theorem isOpenMonotonePath_mono {ω₁ ω₂ : LRBond → Bool} (h : ω₁ ≤ ω₂) (x : ℤ) {n : ℕ}
    {r : Fin n → ℕ+} :
    isOpenMonotonePath ω₁ x r → isOpenMonotonePath ω₂ x r :=
  fun hp k ↦ bondOpen_mono h (hp k)

/-- Prefix restriction of an open monotone path is an open monotone path. -/
theorem isOpenMonotonePath_castLE {ω : LRBond → Bool} {x : ℤ} {m n : ℕ} (hmn : m ≤ n)
    {r : Fin n → ℕ+} (hr : isOpenMonotonePath ω x r) :
    isOpenMonotonePath ω x (fun i : Fin m ↦ r (Fin.castLE hmn i)) := by
  intro k
  have hk : Fin.castLE (Nat.succ_le_succ hmn) k.castSucc =
      (Fin.castLE hmn k).castSucc := by ext; simp
  have hks : Fin.castLE (Nat.succ_le_succ hmn) k.succ = (Fin.castLE hmn k).succ := by
    ext; simp
  rw [pathPos_castLE, pathPos_castLE, hk, hks]
  exact hr (Fin.castLE hmn k)

/-- For any fixed monotone path, the event that it is open is measurable. -/
theorem measurableSet_isOpenMonotonePath (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    MeasurableSet {ω : LRBond → Bool | isOpenMonotonePath ω x r} := by
  rw [show {ω : LRBond → Bool | isOpenMonotonePath ω x r} =
      ⋂ k : Fin n, {ω : LRBond → Bool | ω (pathBond x r k) = true} by
    ext ω
    simp [isOpenMonotonePath_iff_forall_pathBond]]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply (pathBond x r k))

/-- Forward cluster $C_\omega^+(x)$ of site $x$: all sites reachable from $x$ by open monotone
paths. -/
def forwardCluster (ω : LRBond → Bool) (x : ℤ) : Set ℤ :=
  {y : ℤ | ∃ (n : ℕ) (r : Fin n → ℕ+), isOpenMonotonePath ω x r ∧ pathPos x r (Fin.last n) = y}

/-- Definitional expansion of `forwardCluster`. -/
theorem forwardCluster_def (ω : LRBond → Bool) (x : ℤ) :
    forwardCluster ω x =
      {y : ℤ | ∃ (n : ℕ) (r : Fin n → ℕ+),
        isOpenMonotonePath ω x r ∧ pathPos x r (Fin.last n) = y} := rfl

/-- Membership characterization for `forwardCluster ω x`. -/
@[simp, grind =]
theorem mem_forwardCluster (ω : LRBond → Bool) (x y : ℤ) :
    y ∈ forwardCluster ω x ↔
      ∃ (n : ℕ) (r : Fin n → ℕ+), isOpenMonotonePath ω x r ∧ pathPos x r (Fin.last n) = y :=
  Iff.rfl

/-- Every site lies in its own forward cluster. -/
theorem self_mem_forwardCluster (ω : LRBond → Bool) (x : ℤ) : x ∈ forwardCluster ω x :=
  ⟨0, finZeroElim, fun k ↦ k.elim0, by simp⟩

/-- Forward clusters grow monotonically with $\omega$. -/
theorem forwardCluster_mono (x : ℤ) : Monotone (fun ω ↦ forwardCluster ω x) :=
  fun _ _ h _ ⟨n, r, hr, hy⟩ ↦ ⟨n, r, isOpenMonotonePath_mono h x hr, hy⟩

/-- Every site in the forward cluster of $x$ satisfies $x \le y$. -/
theorem le_of_mem_forwardCluster {ω : LRBond → Bool} {x y : ℤ}
    (hy : y ∈ forwardCluster ω x) : x ≤ y := by
  rcases hy with ⟨n, r, _, rfl⟩
  nth_rw 1 [← pathPos_zero x r]
  exact (pathPos_strictMono x r).monotone (Fin.zero_le _)

private lemma reachable_of_pathPos {ω : LRBond → Bool} (x : ℤ) :
    ∀ {n : ℕ} (r : Fin n → ℕ+), isOpenMonotonePath ω x r →
      (lrOpenGraph ω).Reachable x (pathPos x r (Fin.last n))
  | 0, r, _ => by simp
  | n + 1, r, hr => by
    have hinit : isOpenMonotonePath ω x (fun i : Fin n ↦ r (Fin.castLE (Nat.le_succ n) i)) :=
      isOpenMonotonePath_castLE (Nat.le_succ n) hr
    have hprev := reachable_of_pathPos x (fun i : Fin n ↦ r (Fin.castLE (Nat.le_succ n) i)) hinit
    have hcast : pathPos x (fun i : Fin n ↦ r (Fin.castLE (Nat.le_succ n) i)) (Fin.last n) =
        pathPos x r (Fin.last n).castSucc := by
      rw [pathPos_castLE x (Nat.le_succ n) r (Fin.last n)]
      rfl
    have hadj : (lrOpenGraph ω).Adj (pathPos x r (Fin.last n).castSucc)
        (pathPos x r (Fin.last (n + 1))) :=
      hr (Fin.last n)
    exact (hcast ▸ hprev).trans hadj.reachable

/-- Every site reachable from $x$ by an open monotone path lies in the unoriented cluster of
$x$. -/
theorem forwardCluster_subset_cluster (ω : LRBond → Bool) (x : ℤ) :
    forwardCluster ω x ⊆ cluster ω x := by
  rintro y ⟨n, r, hr, rfl⟩
  exact reachable_of_pathPos x r hr

private lemma reachable_of_fin_tuple {V : Type*} (H : SimpleGraph V) : ∀ (k : ℕ) {u v : V}
    (w : Fin (k + 1) → V), w 0 = u → w (Fin.last k) = v →
      (∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ)) → H.Reachable u v
  | 0, _, _, w, h0, hlast, _ => h0 ▸ hlast ▸ Reachable.refl (w 0)
  | k + 1, _, _, w, h0, hlast, hadj => (h0 ▸ (hadj 0).reachable).trans
      (reachable_of_fin_tuple H k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
        simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma reachable_iff_fin_tuple {V : Type*} (H : SimpleGraph V) (u v : V) :
    H.Reachable u v ↔ ∃ (k : ℕ) (w : Fin (k + 1) → V),
      w 0 = u ∧ w (Fin.last k) = v ∧ ∀ j : Fin k, H.Adj (w j.castSucc) (w j.succ) :=
  ⟨fun ⟨p⟩ ↦ ⟨p.length, fun i ↦ p.getVert i, p.getVert_zero, p.getVert_length, fun j ↦ by
    simpa only [Fin.val_castSucc, Fin.val_succ] using p.adj_getVert_succ j.isLt⟩,
    fun ⟨k, w, h0, hlast, hadj⟩ ↦ reachable_of_fin_tuple H k w h0 hlast hadj⟩

/-- Pointwise cluster membership `{ω | y ∈ cluster ω x}` is measurable. -/
theorem measurableSet_cluster_mem (x y : ℤ) :
    MeasurableSet {ω : LRBond → Bool | y ∈ cluster ω x} := by
  have heq : {ω : LRBond → Bool | y ∈ cluster ω x} =
      ⋃ (k : ℕ) (w : Fin (k + 1) → ℤ) (_ : w 0 = x) (_ : w (Fin.last k) = y),
        ⋂ j : Fin k, {ω : LRBond → Bool | bondOpen ω (w j.castSucc) (w j.succ)} := by
    ext ω
    simp only [mem_cluster, reachable_iff_fin_tuple, lrOpenGraph_adj, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_iInter, exists_prop]
  rw [heq]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iInter fun _ ↦
    measurableSet_bondOpen _ _

/-- The event that the unoriented cluster of $0$ is infinite is measurable. -/
theorem measurableSet_cluster_infinite :
    MeasurableSet {ω : LRBond → Bool | (cluster ω 0).Infinite} :=
  SimpleGraph.measurableSet_infinite_of_forall_mem fun y ↦ measurableSet_cluster_mem 0 y

/-- The event that the unoriented cluster of $0$ is infinite is an upper set. -/
theorem isUpperSet_cluster_infinite :
    IsUpperSet {ω : LRBond → Bool | (cluster ω 0).Infinite} :=
  fun _ _ hle hω ↦ hω.mono (cluster_mono 0 hle)

/-- Pointwise forward-cluster membership `{ω | y ∈ forwardCluster ω x}` is measurable. -/
theorem measurableSet_forwardCluster_mem (x y : ℤ) :
    MeasurableSet {ω : LRBond → Bool | y ∈ forwardCluster ω x} := by
  have heq : {ω : LRBond → Bool | y ∈ forwardCluster ω x} =
      ⋃ (n : ℕ) (r : Fin n → ℕ+) (_ : pathPos x r (Fin.last n) = y),
        {ω : LRBond → Bool | isOpenMonotonePath ω x r} := by
    ext ω
    simp [mem_forwardCluster, and_comm]
  rw [heq]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ measurableSet_isOpenMonotonePath x _

/-- The event that the forward cluster of $0$ is infinite is measurable. -/
theorem measurableSet_forwardCluster_infinite :
    MeasurableSet {ω : LRBond → Bool | (forwardCluster ω 0).Infinite} :=
  SimpleGraph.measurableSet_infinite_of_forall_mem fun y ↦ measurableSet_forwardCluster_mem 0 y

/-- The event that the forward cluster of $0$ is infinite is an upper set. -/
theorem isUpperSet_forwardCluster_infinite :
    IsUpperSet {ω : LRBond → Bool | (forwardCluster ω 0).Infinite} :=
  fun _ _ hle hω ↦ hω.mono (forwardCluster_mono 0 hle)

/-- Unoriented percolation probability $\theta(C) = \mathbb{P}(\lvert C(0)\rvert = \infty)$ at
parameters $\sigma, C$. -/
noncomputable def theta (σ C : ℝ) : ℝ :=
  (lrMeasure σ C).real {ω | (cluster ω 0).Infinite}

/-- Definitional expansion of `theta`. -/
theorem theta_def (σ C : ℝ) :
    theta σ C = (lrMeasure σ C).real {ω | (cluster ω 0).Infinite} := rfl

/-- Nonnegativity of `theta σ C`. -/
theorem theta_nonneg (σ C : ℝ) : 0 ≤ theta σ C :=
  measureReal_nonneg

/-- Upper bound `theta σ C ≤ 1`. -/
theorem theta_le_one (σ C : ℝ) : theta σ C ≤ 1 :=
  measureReal_le_one

/-- Oriented percolation probability $\theta_{\mathrm{or}}(C) =
\mathbb{P}(\lvert C^+(0)\rvert = \infty)$ at parameters $\sigma, C$. -/
noncomputable def thetaOriented (σ C : ℝ) : ℝ :=
  (lrMeasure σ C).real {ω | (forwardCluster ω 0).Infinite}

/-- Definitional expansion of `thetaOriented`. -/
theorem thetaOriented_def (σ C : ℝ) :
    thetaOriented σ C = (lrMeasure σ C).real {ω | (forwardCluster ω 0).Infinite} := rfl

/-- Nonnegativity of `thetaOriented σ C`. -/
theorem thetaOriented_nonneg (σ C : ℝ) : 0 ≤ thetaOriented σ C :=
  measureReal_nonneg

/-- Upper bound `thetaOriented σ C ≤ 1`. -/
theorem thetaOriented_le_one (σ C : ℝ) : thetaOriented σ C ≤ 1 :=
  measureReal_le_one

/-- Critical threshold $C_c(\sigma) = \inf\{C \in (0, 1] \mid \theta(C) > 0\}$. -/
noncomputable def critC (σ : ℝ) : ℝ :=
  sInf {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < theta σ C}

/-- Definitional expansion of `critC`. -/
theorem critC_def (σ : ℝ) :
    critC σ = sInf {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < theta σ C} := rfl

/-- Oriented critical threshold $C_{\mathrm{or}}(\sigma) =
\inf\{C \in (0, 1] \mid \theta_{\mathrm{or}}(C) > 0\}$. -/
noncomputable def critCOriented (σ : ℝ) : ℝ :=
  sInf {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < thetaOriented σ C}

/-- Definitional expansion of `critCOriented`. -/
theorem critCOriented_def (σ : ℝ) :
    critCOriented σ = sInf {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < thetaOriented σ C} := rfl

end GraphClustersAndThresholds

/-! ### Boundary values, monotonicity, and threshold ordering -/

section OrderingAndBoundary

private lemma lrMeasure_zero_eq_dirac (σ : ℝ) :
    lrMeasure σ 0 = Measure.dirac (fun _ : LRBond ↦ false) := by
  rw [lrMeasure_def]
  have hp : (fun e : LRBond ↦ lrUnitProb σ 0 (lrBondLen e)) = (0 : LRBond → unitInterval) := by
    ext e
    simp
  rw [hp, bernoulliProdMeasure_zero]

/-- At $C = 0$, the unoriented percolation probability vanishes. -/
@[simp]
theorem theta_zero (σ : ℝ) : theta σ 0 = 0 := by
  rw [theta_def, lrMeasure_zero_eq_dirac, measureReal_def,
    Measure.dirac_apply' _ measurableSet_cluster_infinite]
  have hnot : (fun _ : LRBond ↦ false) ∉ {ω : LRBond → Bool | (cluster ω 0).Infinite} := by
    intro hinf
    refine hinf ((Set.finite_singleton (0 : ℤ)).subset fun y hy ↦ ?_)
    rcases hy with ⟨p⟩
    cases p with
    | nil => rfl
    | cons hadj _ =>
      have : bondOpen (fun _ : LRBond ↦ false) 0 _ := hadj
      rcases this with ⟨_, hfalse⟩
      simp at hfalse
  simp [hnot]

/-- At $C = 0$, the oriented percolation probability vanishes. -/
@[simp]
theorem thetaOriented_zero (σ : ℝ) : thetaOriented σ 0 = 0 := by
  rw [thetaOriented_def, lrMeasure_zero_eq_dirac, measureReal_def,
    Measure.dirac_apply' _ measurableSet_forwardCluster_infinite]
  have hnot :
      (fun _ : LRBond ↦ false) ∉ {ω : LRBond → Bool | (forwardCluster ω 0).Infinite} := by
    intro hinf
    refine hinf ((Set.finite_singleton (0 : ℤ)).subset fun y ⟨n, r, hr, hy⟩ ↦ ?_)
    cases n with
    | zero => simpa using hy.symm
    | succ n =>
      rcases hr 0 with ⟨_, hfalse⟩
      simp at hfalse
  simp [hnot]

private def nnBond (n : ℕ) : LRBond :=
  ⟨(n, n + 1), by omega⟩

private lemma lrBondLen_nnBond (n : ℕ) : lrBondLen (nnBond n) = 1 := by
  apply PNat.eq
  rw [← Int.natCast_inj, lrBondLen_coe]
  simp [nnBond]

/-- At $C = 1$, all nearest-neighbor bonds are open almost surely, so `thetaOriented σ 1 = 1`. -/
@[simp]
theorem thetaOriented_one (σ : ℝ) : thetaOriented σ 1 = 1 := by
  have hae_step : ∀ n : ℕ, ∀ᵐ ω ∂lrMeasure σ 1, ω (nnBond n) = true := by
    intro n
    rw [ae_iff]
    have hcomp : {ω : LRBond → Bool | ¬ω (nnBond n) = true} =
        {ω : LRBond → Bool | ω (nnBond n) = false} := by
      ext ω
      cases ω (nnBond n) <;> simp
    rw [hcomp, lrMeasure_def, bernoulliProdMeasure_eval_false, lrBondLen_nnBond,
      lrUnitProb_one_one]
    simp
  have hae_all : ∀ᵐ ω ∂lrMeasure σ 1, ∀ n : ℕ, ω (nnBond n) = true :=
    ae_all_iff.mpr hae_step
  have hae_inf : ∀ᵐ ω ∂lrMeasure σ 1, (forwardCluster ω 0).Infinite := by
    filter_upwards [hae_all] with ω hω
    have hsub : Set.range (Int.ofNat) ⊆ forwardCluster ω 0 := by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, fun _ ↦ 1, ?_, ?_⟩
      · intro k
        have hpos : ∀ j : Fin (n + 1),
            pathPos 0 (fun _ : Fin n ↦ (1 : ℕ+)) j = (j.1 : ℤ) := by
          intro j
          change (0 : ℤ) + ∑ _ : Fin j.1, (1 : ℤ) = (j.1 : ℤ)
          simp
        rw [hpos k.castSucc, hpos k.succ, Fin.val_castSucc, Fin.val_succ, bondOpen_of_lt (by omega)]
        exact hω k.1
      · simp [pathPos_last]
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Int.ofNat_injective)
  have hzero : lrMeasure σ 1 {ω | (forwardCluster ω 0).Infinite}ᶜ = 0 := ae_iff.mp hae_inf
  have hone : lrMeasure σ 1 {ω | (forwardCluster ω 0).Infinite} = 1 := by
    rw [← compl_compl {ω : LRBond → Bool | (forwardCluster ω 0).Infinite},
      prob_compl_eq_one_sub measurableSet_forwardCluster_infinite.compl, hzero, tsub_zero]
  rw [thetaOriented_def, measureReal_def, hone, ENNReal.toReal_one]

/-- At $C = 1$, all nearest-neighbor bonds are open almost surely, so `theta σ 1 = 1`. -/
@[simp]
theorem theta_one (σ : ℝ) : theta σ 1 = 1 :=
  le_antisymm (theta_le_one σ 1) (by
    calc
      (1 : ℝ) = thetaOriented σ 1 := (thetaOriented_one σ).symm
      _ ≤ theta σ 1 := by
        rw [thetaOriented_def, theta_def]
        exact measureReal_mono fun ω hω ↦ hω.mono (forwardCluster_subset_cluster ω 0))

/-- For all $\sigma \in \mathbb{R}$, $1$ belongs to the oriented supercritical set. -/
theorem one_mem_supercriticalOriented (σ : ℝ) :
    (1 : ℝ) ∈ {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < thetaOriented σ C} :=
  ⟨⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- For all $\sigma \in \mathbb{R}$, $1$ belongs to the unoriented supercritical set. -/
theorem one_mem_supercritical (σ : ℝ) :
    (1 : ℝ) ∈ {C : ℝ | C ∈ Set.Ioc 0 1 ∧ 0 < theta σ C} :=
  ⟨⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- Oriented percolation probability is dominated by unoriented percolation probability:
$\theta_{\mathrm{or}}(C) \le \theta(C)$. -/
theorem thetaOriented_le_theta (σ C : ℝ) : thetaOriented σ C ≤ theta σ C := by
  rw [thetaOriented_def, theta_def]
  exact measureReal_mono fun ω hω ↦ hω.mono (forwardCluster_subset_cluster ω 0)

/-- Monotonicity of `theta σ C` in $C$. -/
theorem theta_mono {σ C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) : theta σ C₁ ≤ theta σ C₂ := by
  rw [theta_def, theta_def, lrMeasure_def, lrMeasure_def]
  exact bernoulliProdMeasure_real_mono_of_isUpperSet
    (fun e ↦ lrUnitProb_mono hC (lrBondLen e))
    isUpperSet_cluster_infinite measurableSet_cluster_infinite

/-- Monotonicity of `thetaOriented σ C` in $C$. -/
theorem thetaOriented_mono {σ C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    thetaOriented σ C₁ ≤ thetaOriented σ C₂ := by
  rw [thetaOriented_def, thetaOriented_def, lrMeasure_def, lrMeasure_def]
  exact bernoulliProdMeasure_real_mono_of_isUpperSet
    (fun e ↦ lrUnitProb_mono hC (lrBondLen e))
    isUpperSet_forwardCluster_infinite measurableSet_forwardCluster_infinite

/-- Nonnegativity of `critC σ`. -/
theorem critC_nonneg (σ : ℝ) : 0 ≤ critC σ :=
  le_csInf ⟨1, one_mem_supercritical σ⟩ fun _ hC ↦ hC.1.1.le

/-- Nonnegativity of `critCOriented σ`. -/
theorem critCOriented_nonneg (σ : ℝ) : 0 ≤ critCOriented σ :=
  le_csInf ⟨1, one_mem_supercriticalOriented σ⟩ fun _ hC ↦ hC.1.1.le

/-- Ordering of critical thresholds: $C_c(\sigma) \le C_{\mathrm{or}}(\sigma)$. -/
theorem critC_le_critCOriented (σ : ℝ) : critC σ ≤ critCOriented σ := by
  rw [critC_def, critCOriented_def]
  refine csInf_le_csInf ⟨0, fun _ hC ↦ hC.1.1.le⟩ ⟨1, one_mem_supercriticalOriented σ⟩ ?_
  rintro C ⟨hC, hpos⟩
  exact ⟨hC, lt_of_lt_of_le hpos (thetaOriented_le_theta σ C)⟩

/-- Upper bound $C_{\mathrm{or}}(\sigma) \le 1$. -/
theorem critCOriented_le_one (σ : ℝ) : critCOriented σ ≤ 1 := by
  rw [critCOriented_def]
  exact csInf_le ⟨0, fun _ hC ↦ hC.1.1.le⟩ (one_mem_supercriticalOriented σ)

end OrderingAndBoundary

/-! ### Zeta series, finite open degree, and first-moment lower bounds -/

section FirstMomentLowerBounds

private def pnatSuccEquiv : ℕ+ ≃ ℕ where
  toFun r := (r : ℕ) - 1
  invFun n := ⟨n + 1, Nat.succ_pos n⟩
  left_inv r := Subtype.ext (Nat.sub_add_cancel r.pos)
  right_inv n := by simp

/-- For $\sigma > 0$, the real part of $\zeta(1 + \sigma)$ is strictly positive. -/
theorem riemannZeta_one_add_re_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (riemannZeta (1 + σ : ℂ)).re := by
  have hs : 1 < 1 + σ := by linarith
  have hsum := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hsum' : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 + σ)))
      (riemannZeta (1 + σ : ℂ)).re := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using hsum
  have hle : ((0 : ℕ) + (1 : ℝ)) ^ (-(1 + σ)) ≤ (riemannZeta (1 + σ : ℂ)).re :=
    hsum'.summable.le_tsum 0 (fun n _ ↦ by positivity) |>.trans_eq hsum'.tsum_eq
  have h0 : ((0 : ℕ) + (1 : ℝ)) ^ (-(1 + σ)) = 1 := by simp
  exact lt_of_lt_of_le zero_lt_one (h0 ▸ hle)

/-- For $\sigma > 0$, the series $\sum_{r \ge 1} p_r$ converges to
$C \cdot \mathrm{Re}\,\zeta(1 + \sigma)$. -/
theorem hasSum_lrProb {σ C : ℝ} (hσ : 0 < σ) :
    HasSum (fun r : ℕ+ ↦ lrProb σ C r) (C * (riemannZeta (1 + σ : ℂ)).re) := by
  have hs : 1 < 1 + σ := by linarith
  have hzeta : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 + σ)))
      (riemannZeta (1 + σ : ℂ)).re := by
    simpa [Complex.ofReal_add, Complex.ofReal_one] using
      TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hmul : HasSum (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(1 + σ)))
      (C * (riemannZeta (1 + σ : ℂ)).re) := hzeta.mul_left C
  refine (pnatSuccEquiv.symm.hasSum_iff).mp ?_
  convert hmul using 1
  ext n
  dsimp [pnatSuccEquiv]
  rw [lrProb_def, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  norm_cast

/-- Extended-real sum $\sum_{r \ge 1} \mathrm{ofReal}(p_r) =
\mathrm{ofReal}(C \cdot \mathrm{Re}\,\zeta(1 + \sigma))$ for $\sigma > 0$ and $C \ge 0$. -/
theorem tsum_ennreal_lrProb {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C) :
    (∑' r : ℕ+, ENNReal.ofReal (lrProb σ C r)) =
      ENNReal.ofReal (C * (riemannZeta (1 + σ : ℂ)).re) := by
  have hsum := hasSum_lrProb (C := C) hσ
  rw [← hsum.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun r ↦ lrProb_nonneg hC0 r) hsum.summable).symm

private def pnatAbs (d : {d : ℤ // d ≠ 0}) : ℕ+ :=
  ⟨d.1.natAbs, Int.natAbs_pos.mpr d.2⟩

private def nonzeroIntEquivPNatBool : {d : ℤ // d ≠ 0} ≃ ℕ+ × Bool where
  toFun d := (pnatAbs d, decide (0 < d.1))
  invFun p := ⟨if p.2 then (p.1 : ℤ) else -(p.1 : ℤ), by cases p.2 <;> simp⟩
  left_inv d := by
    ext
    rcases lt_or_gt_of_ne d.2 with hneg | hpos
    · have hf : decide (0 < d.1) = false := decide_eq_false hneg.not_gt
      simp [pnatAbs, hf, Int.ofNat_natAbs_of_nonpos hneg.le]
    · have ht : decide (0 < d.1) = true := decide_eq_true hpos
      simp [pnatAbs, ht, Int.natAbs_of_nonneg hpos.le]
  right_inv p := by
    rcases p with ⟨r, b⟩
    cases b <;> refine Prod.ext (PNat.eq ?_) ?_ <;> simp [pnatAbs]

private def finSuccProdEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons (α := fun _ ↦ α) p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp

private lemma tsum_fin_prod_ennreal {α : Type*} (f : α → ℝ≥0∞) :
    ∀ n : ℕ, (∑' r : Fin n → α, ∏ k : Fin n, f (r k)) = (∑' a : α, f a) ^ n
  | 0 => by
    have : Unique (Fin 0 → α) := ⟨⟨finZeroElim⟩, fun g ↦ funext fun i ↦ i.elim0⟩
    simp
  | n + 1 => by
    let g : α × (Fin n → α) → ℝ≥0∞ :=
      fun p ↦ ∏ k : Fin (n + 1), f (Fin.cons (α := fun _ ↦ α) p.1 p.2 k)
    rw [← (finSuccProdEquiv α n).symm.tsum_eq
      (fun r : Fin (n + 1) → α ↦ ∏ k : Fin (n + 1), f (r k))]
    change (∑' p : α × (Fin n → α), g p) = (∑' a : α, f a) ^ (n + 1)
    rw [_root_.tsum_prod' (f := g)]
    have hstep : (∑' a : α, ∑' r' : Fin n → α, g (a, r')) =
        ∑' a : α, f a * ∑' r' : Fin n → α, ∏ k : Fin n, f (r' k) := by
      refine tsum_congr fun a ↦ ?_
      simp_rw [g, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact ENNReal.tsum_mul_left
    rw [hstep, tsum_fin_prod_ennreal f n, ENNReal.tsum_mul_right, pow_succ']

private lemma tsum_nonzeroInt_lrProb {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C) :
    (∑' d : {d : ℤ // d ≠ 0}, ENNReal.ofReal (lrProb σ C (pnatAbs d))) =
      ENNReal.ofReal (2 * C * (riemannZeta (1 + σ : ℂ)).re) := by
  have heq : (∑' d : {d : ℤ // d ≠ 0}, ENNReal.ofReal (lrProb σ C (pnatAbs d))) =
      ∑' p : ℕ+ × Bool, ENNReal.ofReal (lrProb σ C p.1) := by
    rw [← nonzeroIntEquivPNatBool.symm.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    rcases p with ⟨r, b⟩
    have hp : pnatAbs (nonzeroIntEquivPNatBool.symm (r, b)) = r := by
      cases b <;> apply PNat.eq <;> simp [nonzeroIntEquivPNatBool, pnatAbs]
    rw [hp]
  rw [heq, _root_.tsum_prod', tsum_congr (fun _ ↦ tsum_fintype _)]
  simp only [Fintype.sum_bool, ← two_mul, ENNReal.tsum_mul_left, tsum_ennreal_lrProb hσ hC0]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]

/-- Almost surely under `lrMeasure σ C` ($\sigma > 0$, $0 \le C \le 1$), every site
$x \in \mathbb{Z}$ has only finitely many incident open bonds. -/
theorem ae_finite_neighbors {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    ∀ᵐ ω ∂lrMeasure σ C, ∀ x : ℤ, {y : ℤ | bondOpen ω x y}.Finite := by
  classical
  refine ae_all_iff.mpr fun x ↦ ?_
  let deg : (LRBond → Bool) → ℝ≥0∞ :=
    fun ω ↦ ∑' y : ℤ, {ω' : LRBond → Bool | bondOpen ω' x y}.indicator 1 ω
  have hmeas_ind : ∀ y : ℤ,
      Measurable ({ω' : LRBond → Bool | bondOpen ω' x y}.indicator (1 : (LRBond → Bool) → ℝ≥0∞)) :=
    fun y ↦ measurable_one.indicator (measurableSet_bondOpen x y)
  have hmeas_deg : Measurable deg := Measurable.tsum hmeas_ind
  have hlint : ∫⁻ ω, deg ω ∂lrMeasure σ C =
      ∑' y : ℤ, lrMeasure σ C {ω | bondOpen ω x y} := by
    rw [lintegral_tsum fun y ↦ (hmeas_ind y).aemeasurable]
    exact tsum_congr fun y ↦ lintegral_indicator_one (measurableSet_bondOpen x y)
  have hshift : (∑' y : ℤ, lrMeasure σ C {ω | bondOpen ω x y}) =
      ∑' d : {d : ℤ // d ≠ 0}, ENNReal.ofReal (lrProb σ C (pnatAbs d)) := by
    let eShift : ℤ ≃ ℤ := Equiv.addLeft x
    rw [← eShift.tsum_eq]
    have hsplit : (∑' d : ℤ, lrMeasure σ C {ω | bondOpen ω x (eShift d)}) =
        ∑' d : {d : ℤ // d ≠ 0}, lrMeasure σ C {ω | bondOpen ω x (x + d.1)} := by
      have h0 : lrMeasure σ C {ω | bondOpen ω x (eShift 0)} = 0 := by simp [eShift]
      have hsub := tsum_eq_add_tsum_ite
        (f := fun d : ℤ ↦ lrMeasure σ C {ω | bondOpen ω x (eShift d)}) (0 : ℤ)
      rw [h0, zero_add] at hsub
      have hsub2 : (∑' d : {d : ℤ // d ≠ 0}, lrMeasure σ C {ω | bondOpen ω x (x + d.1)}) =
          ∑' d : ℤ, ({d : ℤ | d ≠ 0}).indicator
            (fun d ↦ lrMeasure σ C {ω | bondOpen ω x (x + d)}) d :=
        tsum_subtype ({d : ℤ | d ≠ 0}) (fun d : ℤ ↦ lrMeasure σ C {ω | bondOpen ω x (x + d)})
      rw [hsub, hsub2]
      refine tsum_congr fun d ↦ ?_
      by_cases hd : d = 0 <;> simp [eShift, hd, Set.indicator]
    rw [hsplit]
    refine tsum_congr fun d ↦ ?_
    refine lrMeasure_bondOpen_ennreal hσ.le hC0 hC1 (r := pnatAbs d) ?_
    simp [pnatAbs]
  have htop : ∫⁻ ω, deg ω ∂lrMeasure σ C ≠ ⊤ := by
    rw [hlint, hshift, tsum_nonzeroInt_lrProb hσ hC0]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂lrMeasure σ C, deg ω < ⊤ := ae_lt_top hmeas_deg htop
  filter_upwards [hae] with ω hω
  have hencard : ({y : ℤ | bondOpen ω x y}.encard : ℝ≥0∞) < ⊤ := by
    have hsum_eq : ({y : ℤ | bondOpen ω x y}.encard : ℝ≥0∞) = deg ω := by
      have h1 : ({y : ℤ | bondOpen ω x y}.encard : ℝ≥0∞) =
          ∑' _ : {y : ℤ | bondOpen ω x y}, (1 : ℝ≥0∞) := by
        simp
      rw [h1, tsum_subtype ({y : ℤ | bondOpen ω x y}) (fun _ : ℤ ↦ (1 : ℝ≥0∞))]
      exact tsum_congr fun y ↦ by by_cases hy : bondOpen ω x y <;> simp [hy]
    rw [hsum_eq]
    exact hω
  refine Set.encard_lt_top_iff.mp ?_
  by_contra htop_enc
  rw [not_lt, top_le_iff] at htop_enc
  simp [htop_enc] at hencard

private def orientedLayer (ω : LRBond → Bool) (x : ℤ) (k : ℕ) : Set ℤ :=
  {y : ℤ | ∃ r : Fin k → ℕ+, isOpenMonotonePath ω x r ∧ pathPos x r (Fin.last k) = y}

private lemma finite_orientedLayer {ω : LRBond → Bool}
    (hfin : ∀ u : ℤ, {v : ℤ | bondOpen ω u v}.Finite) (x : ℤ) :
    ∀ k : ℕ, (orientedLayer ω x k).Finite
  | 0 => by
    refine (Set.finite_singleton x).subset ?_
    rintro y ⟨r, _, hy⟩
    simpa using hy.symm
  | k + 1 => by
    have hsub : orientedLayer ω x (k + 1) ⊆
        ⋃ u ∈ orientedLayer ω x k, {v : ℤ | bondOpen ω u v} := by
      rintro y ⟨r, hr, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨pathPos x r (Fin.last k).castSucc, ?_, ?_⟩
      · refine ⟨fun i : Fin k ↦ r (Fin.castLE (Nat.le_succ k) i),
          isOpenMonotonePath_castLE (Nat.le_succ k) hr, ?_⟩
        rw [pathPos_castLE x (Nat.le_succ k) r (Fin.last k)]
        rfl
      · exact hr (Fin.last k)
    exact ((finite_orientedLayer hfin x k).biUnion fun u _ ↦ hfin u).subset hsub

/-- If every site has finite open degree and the forward cluster of $0$ is infinite, then for
every $n \in \mathbb{N}$ there exists an open monotone path of length $n$ starting at $0$. -/
theorem exists_isOpenMonotonePath_of_infinite {ω : LRBond → Bool}
    (hfin : ∀ u : ℤ, {v : ℤ | bondOpen ω u v}.Finite) (hinf : (forwardCluster ω 0).Infinite)
    (n : ℕ) :
    ∃ r : Fin n → ℕ+, isOpenMonotonePath ω 0 r := by
  have hfinU : (⋃ k ∈ Finset.range n, orientedLayer ω 0 k).Finite :=
    (Finset.finite_toSet _).biUnion fun k _ ↦ finite_orientedLayer hfin 0 k
  obtain ⟨y, hy_fc, hy_not⟩ := (hinf.sdiff hfinU).nonempty
  rcases hy_fc with ⟨k, r, hr, rfl⟩
  have hk : n ≤ k := by
    by_contra hlt
    exact hy_not (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_not_le hlt),
      ⟨r, hr, rfl⟩⟩)
  exact ⟨fun i : Fin n ↦ r (Fin.castLE hk i), isOpenMonotonePath_castLE hk hr⟩

/-- Exact probability of an open monotone path of length $n$ with step lengths
$r : \mathrm{Fin}\,n \to \mathbb{N}^+$ under `lrMeasure σ C` when $\sigma \ge 0$ and
$0 \le C \le 1$. -/
theorem lrMeasure_isOpenMonotonePath {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (x : ℤ) {n : ℕ} (r : Fin n → ℕ+) :
    lrMeasure σ C {ω | isOpenMonotonePath ω x r} =
      ∏ k : Fin n, ENNReal.ofReal (lrProb σ C (r k)) := by
  have hset : {ω : LRBond → Bool | isOpenMonotonePath ω x r} =
      {ω : LRBond → Bool | ∀ k : Fin n, ω (pathBond x r k) = true} := by
    ext ω
    exact isOpenMonotonePath_iff_forall_pathBond ω x r
  rw [hset, lrMeasure_forall_bond_open σ C (pathBond x r) (injective_pathBond x r)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [lrBondLen_pathBond, lrUnitProb_coe hσ hC0 hC1]

private lemma ofReal_eq_zero_of_le_pow {a : ℝ} (ha : 0 ≤ a) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hle : ∀ n : ℕ, ENNReal.ofReal a ≤ (ENNReal.ofReal q) ^ n) : a = 0 := by
  have hpow : ∀ n : ℕ, a ≤ q ^ n := fun n ↦ by
    have h := hle n
    rw [← ENNReal.ofReal_pow hq0 n] at h
    exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hq0 n)).mp h
  have hle0 : a ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      (Filter.Eventually.of_forall hpow)
  exact le_antisymm hle0 ha

/-- Subcritical oriented first-moment bound: if $\sigma > 0$, $0 \le C \le 1$, and
$C \zeta(1 + \sigma) < 1$, then $\theta_{\mathrm{or}}(C) = 0$. -/
theorem thetaOriented_eq_zero_of_mul_zeta_lt_one {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) (hlt : C * (riemannZeta (1 + σ : ℂ)).re < 1) :
    thetaOriented σ C = 0 := by
  have hzeta_pos : 0 < (riemannZeta (1 + σ : ℂ)).re := riemannZeta_one_add_re_pos hσ
  have hq0 : 0 ≤ C * (riemannZeta (1 + σ : ℂ)).re := mul_nonneg hC0 hzeta_pos.le
  refine ofReal_eq_zero_of_le_pow (thetaOriented_nonneg σ C) hq0 hlt fun n ↦ ?_
  let N : (LRBond → Bool) → ℝ≥0∞ :=
    fun ω ↦ ∑' r : Fin n → ℕ+, {ω' : LRBond → Bool | isOpenMonotonePath ω' 0 r}.indicator 1 ω
  have hmeasN : Measurable N := Measurable.tsum fun r ↦
    measurable_one.indicator (measurableSet_isOpenMonotonePath 0 r)
  have hae_le : {ω : LRBond → Bool | (forwardCluster ω 0).Infinite} ≤ᵐ[lrMeasure σ C]
      {ω : LRBond → Bool | 1 ≤ N ω} := by
    filter_upwards [ae_finite_neighbors hσ hC0 hC1] with ω hfin hinf
    obtain ⟨r, hr⟩ := exists_isOpenMonotonePath_of_infinite hfin hinf n
    have h1 : (1 : ℝ≥0∞) =
        {ω' : LRBond → Bool | isOpenMonotonePath ω' 0 r}.indicator 1 ω := by
      simp [hr]
    rw [h1]
    exact le_tsum (fun r' : Fin n → ℕ+ ↦
      {ω' : LRBond → Bool | isOpenMonotonePath ω' 0 r'}.indicator (1 : (LRBond → Bool) → ℝ≥0∞) ω) r
  have hmeas_le : lrMeasure σ C {ω | (forwardCluster ω 0).Infinite} ≤
      lrMeasure σ C {ω | 1 ≤ N ω} :=
    measure_mono_ae hae_le
  have hmarkov : lrMeasure σ C {ω | 1 ≤ N ω} ≤ ∫⁻ ω, N ω ∂lrMeasure σ C := by
    simpa only [one_mul] using mul_meas_ge_le_lintegral hmeasN 1
  have hlint : ∫⁻ ω, N ω ∂lrMeasure σ C =
      (ENNReal.ofReal (C * (riemannZeta (1 + σ : ℂ)).re)) ^ n := by
    rw [lintegral_tsum fun r ↦
      (measurable_one.indicator (measurableSet_isOpenMonotonePath 0 r)).aemeasurable]
    have hcongr : (∑' r : Fin n → ℕ+,
        ∫⁻ ω, {ω' : LRBond → Bool | isOpenMonotonePath ω' 0 r}.indicator 1 ω ∂lrMeasure σ C) =
        ∑' r : Fin n → ℕ+, ∏ k : Fin n, ENNReal.ofReal (lrProb σ C (r k)) := by
      refine tsum_congr fun r ↦ ?_
      rw [lintegral_indicator_one (measurableSet_isOpenMonotonePath 0 r),
        lrMeasure_isOpenMonotonePath hσ.le hC0 hC1 0]
    rw [hcongr, tsum_fin_prod_ennreal (fun s : ℕ+ ↦ ENNReal.ofReal (lrProb σ C s)) n,
      tsum_ennreal_lrProb hσ hC0]
  have hreal : ENNReal.ofReal (thetaOriented σ C) =
      lrMeasure σ C {ω | (forwardCluster ω 0).Infinite} := by
    rw [thetaOriented_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hreal ▸ hmeas_le.trans (hmarkov.trans hlint.le)

/-- Oriented first-moment lower bound: for $\sigma > 0$ (in particular $0 < \sigma < 1$),
$C_{\mathrm{or}}(\sigma) \ge \zeta(1 + \sigma)^{-1}$. -/
theorem critCOriented_ge_inv_zeta {σ : ℝ} (hσ0 : 0 < σ) :
    (riemannZeta (1 + σ : ℂ)).re⁻¹ ≤ critCOriented σ := by
  have hzeta_pos : 0 < (riemannZeta (1 + σ : ℂ)).re := riemannZeta_one_add_re_pos hσ0
  rw [critCOriented_def]
  refine le_csInf ⟨1, one_mem_supercriticalOriented σ⟩ fun C ⟨hC, hpos⟩ ↦ ?_
  by_contra hlt
  have hlt' : C < (riemannZeta (1 + σ : ℂ)).re⁻¹ := lt_of_not_ge hlt
  have hmul : C * (riemannZeta (1 + σ : ℂ)).re < 1 :=
    calc
      C * (riemannZeta (1 + σ : ℂ)).re <
          (riemannZeta (1 + σ : ℂ)).re⁻¹ * (riemannZeta (1 + σ : ℂ)).re :=
        mul_lt_mul_of_pos_right hlt' hzeta_pos
      _ = 1 := inv_mul_cancel₀ hzeta_pos.ne'
  have hz : thetaOriented σ C = 0 :=
    thetaOriented_eq_zero_of_mul_zeta_lt_one hσ0 hC.1.le hC.2 hmul
  exact absurd hpos (by linarith)

private def walkPos (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) (k : Fin (n + 1)) : ℤ :=
  x + ∑ i : Fin k.1, (s (Fin.castLE (Nat.le_of_lt_succ k.2) i)).1

@[simp]
private lemma walkPos_zero (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) :
    walkPos x s 0 = x := by
  change x + ∑ i : Fin 0, _ = x
  simp

private lemma walkPos_succ (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) (k : Fin n) :
    walkPos x s k.succ = walkPos x s k.castSucc + (s k).1 := by
  change x + ∑ i : Fin (k.1 + 1), (s (Fin.castLE (Nat.le_of_lt_succ k.succ.2) i)).1 =
    (x + ∑ i : Fin k.1, (s (Fin.castLE (Nat.le_of_lt_succ k.castSucc.2) i)).1) + (s k).1
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castLE]
  ring

private lemma walkPos_ne_succ (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) (k : Fin n) :
    walkPos x s k.castSucc ≠ walkPos x s k.succ := by
  rw [walkPos_succ]
  intro h
  exact (s k).2 (by omega)

private def walkBond (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) (k : Fin n) : LRBond :=
  mkBond (walkPos x s k.castSucc) (walkPos x s k.succ) (walkPos_ne_succ x s k)

private lemma lrBondLen_walkBond (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) (k : Fin n) :
    lrBondLen (walkBond x s k) = pnatAbs (s k) := by
  apply PNat.eq
  rw [walkBond, lrBondLen_mkBond, walkPos_succ]
  have hsub : walkPos x s k.castSucc + (s k).1 - walkPos x s k.castSucc = (s k).1 := by ring
  rw [hsub]
  rfl

private lemma injective_walkBond_of_injective_walkPos (x : ℤ) {n : ℕ}
    (s : Fin n → {d : ℤ // d ≠ 0}) (hinj : Function.Injective (walkPos x s)) :
    Function.Injective (walkBond x s) := by
  intro j k hjk
  rw [walkBond, walkBond, mkBond_eq_iff] at hjk
  rcases hjk with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hcast := hinj h1
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · have hj := congrArg Fin.val (hinj h1)
    have hk := congrArg Fin.val (hinj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hj hk
    omega

private def isOpenWalk (ω : LRBond → Bool) (x : ℤ) {n : ℕ}
    (s : Fin n → {d : ℤ // d ≠ 0}) : Prop :=
  ∀ k : Fin n, bondOpen ω (walkPos x s k.castSucc) (walkPos x s k.succ)

private lemma isOpenWalk_iff_forall_walkBond (ω : LRBond → Bool) (x : ℤ) {n : ℕ}
    (s : Fin n → {d : ℤ // d ≠ 0}) :
    isOpenWalk ω x s ↔ ∀ k : Fin n, ω (walkBond x s k) = true := by
  refine forall_congr' fun k ↦ ?_
  exact bondOpen_iff_mem ω (walkPos_ne_succ x s k)

private lemma measurableSet_isOpenWalk (x : ℤ) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) :
    MeasurableSet {ω : LRBond → Bool | isOpenWalk ω x s} := by
  rw [show {ω : LRBond → Bool | isOpenWalk ω x s} =
      ⋂ k : Fin n, {ω : LRBond → Bool | ω (walkBond x s k) = true} by
    ext ω
    simp [isOpenWalk_iff_forall_walkBond]]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply (walkBond x s k))

private def graphBall (ω : LRBond → Bool) (x : ℤ) : ℕ → Set ℤ
  | 0 => {x}
  | k + 1 => {x} ∪ ⋃ u ∈ {u : ℤ | bondOpen ω x u}, graphBall ω u k

private lemma finite_graphBall {ω : LRBond → Bool}
    (hfin : ∀ u : ℤ, {v : ℤ | bondOpen ω u v}.Finite) :
    ∀ (k : ℕ) (x : ℤ), (graphBall ω x k).Finite
  | 0, x => Set.finite_singleton x
  | k + 1, x => (Set.finite_singleton x).union
      ((hfin x).biUnion fun u _ ↦ finite_graphBall hfin k u)

private lemma end_mem_graphBall_of_walk {ω : LRBond → Bool} :
    ∀ {x y : ℤ} (p : (lrOpenGraph ω).Walk x y), y ∈ graphBall ω x p.length
  | x, _, .nil => Set.mem_singleton x
  | x, y, .cons (v := u) hadj q => by
    have hq := end_mem_graphBall_of_walk q
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨u, hadj, hq⟩)

private lemma exists_selfAvoidingWalk_of_infinite {ω : LRBond → Bool}
    (hfin : ∀ u : ℤ, {v : ℤ | bondOpen ω u v}.Finite) (hinf : (cluster ω 0).Infinite)
    (n : ℕ) :
    ∃ s : Fin n → {d : ℤ // d ≠ 0}, isOpenWalk ω 0 s ∧ Function.Injective (walkPos 0 s) := by
  have hfinU : (⋃ k ∈ Finset.range n, graphBall ω 0 k).Finite :=
    (Finset.finite_toSet _).biUnion fun k _ ↦ finite_graphBall hfin k 0
  obtain ⟨y, hy_cl, hy_not⟩ := (hinf.sdiff hfinU).nonempty
  rcases hy_cl with ⟨w⟩
  let p : (lrOpenGraph ω).Path 0 y := w.toPath
  have hlen : n ≤ p.1.length := by
    by_contra hlt
    exact hy_not (Set.mem_iUnion₂.mpr ⟨p.1.length, Finset.mem_range.mpr (Nat.lt_of_not_le hlt),
      end_mem_graphBall_of_walk p.1⟩)
  let s : Fin n → {d : ℤ // d ≠ 0} := fun k ↦
    ⟨p.1.getVert (k.1 + 1) - p.1.getVert k.1, by
      have hadj : (lrOpenGraph ω).Adj (p.1.getVert k.1) (p.1.getVert (k.1 + 1)) :=
        p.1.adj_getVert_succ (lt_of_lt_of_le k.isLt hlen)
      exact sub_ne_zero.mpr hadj.ne.symm⟩
  have hpos : ∀ j : Fin (n + 1), walkPos 0 s j = p.1.getVert j.1 := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      simp [p.1.getVert_zero]
    | succ j ih =>
      have hk : j < n := Nat.lt_of_succ_lt_succ hj
      let k : Fin n := ⟨j, hk⟩
      have hk_succ : k.succ = ⟨j + 1, hj⟩ := rfl
      have hk_cast : k.castSucc = ⟨j, Nat.lt_succ_of_lt hk⟩ := rfl
      rw [← hk_succ, walkPos_succ, hk_cast, ih (Nat.lt_succ_of_lt hk)]
      simp [s, k]
  refine ⟨s, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [hpos k.castSucc, hpos k.succ]
    simpa [Fin.val_castSucc, Fin.val_succ] using p.1.adj_getVert_succ (lt_of_lt_of_le k.isLt hlen)
  · rw [hpos j, hpos k] at hjk
    have hj_len : j.1 < p.1.support.length := by
      rw [p.1.length_support]
      omega
    have hk_len : k.1 < p.1.support.length := by
      rw [p.1.length_support]
      omega
    have hj_eq : p.1.getVert j.1 = p.1.support.get ⟨j.1, hj_len⟩ := by
      have := congrFun (p.1.getVert_comp_val_eq_get_support) ⟨j.1, hj_len⟩
      simpa using this
    have hk_eq : p.1.getVert k.1 = p.1.support.get ⟨k.1, hk_len⟩ := by
      have := congrFun (p.1.getVert_comp_val_eq_get_support) ⟨k.1, hk_len⟩
      simpa using this
    rw [hj_eq, hk_eq] at hjk
    have hinj_sup := (List.nodup_iff_injective_get.mp p.isPath.support_nodup) hjk
    exact Fin.ext (by simpa using congrArg Fin.val hinj_sup)

private lemma lrMeasure_isOpenWalk_of_injective {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0})
    (hinj : Function.Injective (walkPos 0 s)) :
    lrMeasure σ C {ω | isOpenWalk ω 0 s} =
      ∏ k : Fin n, ENNReal.ofReal (lrProb σ C (pnatAbs (s k))) := by
  have hset : {ω : LRBond → Bool | isOpenWalk ω 0 s} =
      {ω : LRBond → Bool | ∀ k : Fin n, ω (walkBond 0 s k) = true} := by
    ext ω
    exact isOpenWalk_iff_forall_walkBond ω 0 s
  rw [hset, lrMeasure_forall_bond_open σ C (walkBond 0 s)
    (injective_walkBond_of_injective_walkPos 0 s hinj)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [lrBondLen_walkBond, lrUnitProb_coe hσ hC0 hC1]

private def sawEvent {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) : Set (LRBond → Bool) :=
  {ω | Function.Injective (walkPos 0 s) ∧ isOpenWalk ω 0 s}

private lemma measurableSet_sawEvent {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) :
    MeasurableSet (sawEvent s) := by
  by_cases hs : Function.Injective (walkPos 0 s)
  · have heq : sawEvent s = {ω | isOpenWalk ω 0 s} := by ext ω; simp [sawEvent, hs]
    rw [heq]
    exact measurableSet_isOpenWalk 0 s
  · have heq : sawEvent s = ∅ := by ext ω; simp [sawEvent, hs]
    rw [heq]
    exact MeasurableSet.empty

private lemma lrMeasure_sawEvent_le {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {n : ℕ} (s : Fin n → {d : ℤ // d ≠ 0}) :
    lrMeasure σ C (sawEvent s) ≤ ∏ k : Fin n, ENNReal.ofReal (lrProb σ C (pnatAbs (s k))) := by
  by_cases hs : Function.Injective (walkPos 0 s)
  · have heq : sawEvent s = {ω | isOpenWalk ω 0 s} := by ext ω; simp [sawEvent, hs]
    rw [heq, lrMeasure_isOpenWalk_of_injective hσ hC0 hC1 s hs]
  · have heq : sawEvent s = ∅ := by ext ω; simp [sawEvent, hs]
    rw [heq, measure_empty]
    exact zero_le

/-- Subcritical unoriented first-moment bound: if $\sigma > 0$, $0 \le C \le 1$, and
$2 C \zeta(1 + \sigma) < 1$, then $\theta(C) = 0$. -/
theorem theta_eq_zero_of_two_mul_zeta_lt_one {σ C : ℝ} (hσ : 0 < σ) (hC0 : 0 ≤ C)
    (hC1 : C ≤ 1) (hlt : 2 * C * (riemannZeta (1 + σ : ℂ)).re < 1) :
    theta σ C = 0 := by
  have hzeta_pos : 0 < (riemannZeta (1 + σ : ℂ)).re := riemannZeta_one_add_re_pos hσ
  have hq0 : 0 ≤ 2 * C * (riemannZeta (1 + σ : ℂ)).re :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) hzeta_pos.le
  refine ofReal_eq_zero_of_le_pow (theta_nonneg σ C) hq0 hlt fun n ↦ ?_
  let M : (LRBond → Bool) → ℝ≥0∞ :=
    fun ω ↦ ∑' s : Fin n → {d : ℤ // d ≠ 0}, (sawEvent s).indicator 1 ω
  have hmeasM : Measurable M := Measurable.tsum fun s ↦
    measurable_one.indicator (measurableSet_sawEvent s)
  have hae_le : {ω : LRBond → Bool | (cluster ω 0).Infinite} ≤ᵐ[lrMeasure σ C]
      {ω : LRBond → Bool | 1 ≤ M ω} := by
    filter_upwards [ae_finite_neighbors hσ hC0 hC1] with ω hfin hinf
    obtain ⟨s, hs_open, hs_inj⟩ := exists_selfAvoidingWalk_of_infinite hfin hinf n
    have h1 : (1 : ℝ≥0∞) = (sawEvent s).indicator 1 ω := by
      simp [sawEvent, hs_inj, hs_open]
    rw [h1]
    exact le_tsum (fun s' : Fin n → {d : ℤ // d ≠ 0} ↦
      (sawEvent s').indicator (1 : (LRBond → Bool) → ℝ≥0∞) ω) s
  have hmeas_le : lrMeasure σ C {ω | (cluster ω 0).Infinite} ≤
      lrMeasure σ C {ω | 1 ≤ M ω} :=
    measure_mono_ae hae_le
  have hmarkov : lrMeasure σ C {ω | 1 ≤ M ω} ≤ ∫⁻ ω, M ω ∂lrMeasure σ C := by
    simpa only [one_mul] using mul_meas_ge_le_lintegral hmeasM 1
  have hlint : ∫⁻ ω, M ω ∂lrMeasure σ C ≤
      (ENNReal.ofReal (2 * C * (riemannZeta (1 + σ : ℂ)).re)) ^ n := by
    rw [lintegral_tsum fun s ↦ (measurable_one.indicator (measurableSet_sawEvent s)).aemeasurable]
    have hterm : (∑' s : Fin n → {d : ℤ // d ≠ 0},
        ∫⁻ ω, (sawEvent s).indicator 1 ω ∂lrMeasure σ C) ≤
        ∑' s : Fin n → {d : ℤ // d ≠ 0},
          ∏ k : Fin n, ENNReal.ofReal (lrProb σ C (pnatAbs (s k))) := by
      refine tsum_le_tsum fun s ↦ ?_
      rw [lintegral_indicator_one (measurableSet_sawEvent s)]
      exact lrMeasure_sawEvent_le hσ.le hC0 hC1 s
    refine hterm.trans_eq ?_
    rw [tsum_fin_prod_ennreal (fun d ↦ ENNReal.ofReal (lrProb σ C (pnatAbs d))) n,
      tsum_nonzeroInt_lrProb hσ hC0]
  have hreal : ENNReal.ofReal (theta σ C) =
      lrMeasure σ C {ω | (cluster ω 0).Infinite} := by
    rw [theta_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact hreal ▸ hmeas_le.trans (hmarkov.trans hlint)

/-- Unoriented first-moment lower bound: for $\sigma > 0$ (in particular $0 < \sigma < 1$),
$C_c(\sigma) \ge (2 \zeta(1 + \sigma))^{-1}$. -/
theorem critC_ge_inv_two_mul_zeta {σ : ℝ} (hσ0 : 0 < σ) :
    (2 * (riemannZeta (1 + σ : ℂ)).re)⁻¹ ≤ critC σ := by
  have hzeta_pos : 0 < (riemannZeta (1 + σ : ℂ)).re := riemannZeta_one_add_re_pos hσ0
  have h2zeta_pos : 0 < 2 * (riemannZeta (1 + σ : ℂ)).re := by positivity
  rw [critC_def]
  refine le_csInf ⟨1, one_mem_supercritical σ⟩ fun C ⟨hC, hpos⟩ ↦ ?_
  by_contra hlt
  have hlt' : C < (2 * (riemannZeta (1 + σ : ℂ)).re)⁻¹ := lt_of_not_ge hlt
  have hmul : 2 * C * (riemannZeta (1 + σ : ℂ)).re < 1 := by
    have h1 : C * (2 * (riemannZeta (1 + σ : ℂ)).re) < 1 :=
      calc
        C * (2 * (riemannZeta (1 + σ : ℂ)).re) <
            (2 * (riemannZeta (1 + σ : ℂ)).re)⁻¹ * (2 * (riemannZeta (1 + σ : ℂ)).re) :=
          mul_lt_mul_of_pos_right hlt' h2zeta_pos
        _ = 1 := inv_mul_cancel₀ h2zeta_pos.ne'
    linarith
  have hz : theta σ C = 0 :=
    theta_eq_zero_of_two_mul_zeta_lt_one hσ0 hC.1.le hC.2 hmul
  exact absurd hpos (by linarith)

end FirstMomentLowerBounds

/-! ### Non-vacuity benchmark witness -/

section NonVacuity

/-- Non-vacuity witness at $\sigma = 1/2$: the critical thresholds satisfy
$0 < C_c(1/2) \le C_{\mathrm{or}}(1/2) \le 1$, with $\theta(1/2, 0) = 0$ and
$\theta_{\mathrm{or}}(1/2, 1) = 1$. -/
theorem exists_nontrivial_threshold_witness :
    0 < critC (1 / 2) ∧ critC (1 / 2) ≤ critCOriented (1 / 2) ∧ critCOriented (1 / 2) ≤ 1 ∧
      theta (1 / 2) 0 = 0 ∧ thetaOriented (1 / 2) 1 = 1 := by
  have hσ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hzeta_pos : 0 < (riemannZeta (1 + ((1 / 2 : ℝ) : ℂ))).re :=
    riemannZeta_one_add_re_pos hσ0
  have hinv_pos : 0 < (2 * (riemannZeta (1 + ((1 / 2 : ℝ) : ℂ))).re)⁻¹ := by positivity
  exact ⟨lt_of_lt_of_le hinv_pos (critC_ge_inv_two_mul_zeta hσ0),
    critC_le_critCOriented (1 / 2), critCOriented_le_one (1 / 2),
    theta_zero (1 / 2), thetaOriented_one (1 / 2)⟩

end NonVacuity

end Papers.arxiv_2610_11872
