module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dzmitry Badziahin, Volodymyr Pavlenkov,
   and Evgeniy Zorin, "Positive Logarithmic Hausdorff Measures of Exceptional Sets for the
   $p$-adic and $t$-adic Littlewood Conjectures", arXiv:2608.22078 (v1),
   https://arxiv.org/abs/2608.22078v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PadicLittlewood
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Analysis.Real.OfDigits
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Orbit Closures and Base-$p$ Return Times for the $p$-adic Littlewood Conjecture

Develops the dynamical and Diophantine properties of orbit closures on `UnitAddCircle`
(`AddCircle (1 : ℝ)`) under multiplication by `p` for counterexamples to the $p$-adic Littlewood
conjecture, following Badziahin, Pavlenkov, and Zorin (`arXiv:2608.22078v1`).

## Main declarations

- `AddCircle.circleMulMap`, `AddCircle.circleMulMap_iterate`, `AddCircle.padicOrbitClosure`,
  `AddCircle.isCompact_padicOrbitClosure`, `AddCircle.mapsTo_circleMulMap_padicOrbitClosure`.
- `AddCircle.padicLittlewoodTerm`, `AddCircle.padicLittlewoodLiminf`,
  `AddCircle.padicLittlewoodSuperlevel`, `AddCircle.padicExceptionalSet`,
  `AddCircle.padicOrbitClosure_subset_padicLittlewoodSuperlevel`,
  `AddCircle.padicOrbitClosure_subset_padicExceptionalSet`,
  `AddCircle.badlyApproximable_of_padicLittlewoodLiminf_pos`,
  `AddCircle.badlyApproximable_of_classicalLittlewood_liminf_pos`.
- `AddCircle.padicOrbitInf`, `AddCircle.padicOrbitInf_pos`,
  `AddCircle.padicOrbitInf_le_of_mem_padicOrbitClosure`,
  `AddCircle.padicLittlewoodLiminf_coe_eq_zero_iff_satisfiesPadicLittlewood`,
  `AddCircle.ratCast_notMem_padicOrbitClosure`, `AddCircle.zero_notMem_padicOrbitClosure`,
  `AddCircle.coe_equivIco_mem_Icc_of_mem_padicOrbitClosure`,
  `AddCircle.isCompact_coe_equivIco_image_padicOrbitClosure`,
  `AddCircle.existsUnique_basePDigits_of_mem_padicOrbitClosure`.
- `AddCircle.basePNatIndex`, `AddCircle.basePNatIndexEquiv`, `AddCircle.basePVal`,
  `AddCircle.basePCylinderSet`, `AddCircle.orbitBasePCylinder`,
  `AddCircle.measurableSet_basePCylinderSet`, `AddCircle.measurableSet_orbitBasePCylinder`,
  `AddCircle.iUnion_basePCylinderSet_eq_univ`, `AddCircle.iUnion_orbitBasePCylinder_eq`,
  `AddCircle.norm_sub_le_of_mem_basePCylinderSet`,
  `AddCircle.card_basePCylinder_inter_Icc_le_three`,
  `AddCircle.lt_add_logb_inv_padicOrbitInf_of_mem_orbitBasePCylinder`,
  `AddCircle.padicReturnConst`, `AddCircle.pairwiseDisjoint_preimage_orbitBasePCylinder`.

## Source correspondence

In `log_hausdorff_measure_Final.tex`:
- `\eqref{eq:plc}`, `\eqref{eq:classical-lc}`:
  `AddCircle.badlyApproximable_of_padicLittlewoodLiminf_pos`,
  `AddCircle.badlyApproximable_of_classicalLittlewood_liminf_pos`.
- `\eqref{eq:map}`–`\eqref{eq:orbit-stability}`:
  `AddCircle.circleMulMap`, `AddCircle.padicOrbitClosure`, `AddCircle.padicLittlewoodLiminf`,
  `AddCircle.padicLittlewoodSuperlevel`, `AddCircle.padicExceptionalSet`,
  `AddCircle.padicOrbitClosure_subset_padicLittlewoodSuperlevel`,
  `AddCircle.padicOrbitClosure_subset_padicExceptionalSet`.
- `\label{s3}`, `\label{cor_no_rat_points}`:
  `AddCircle.padicOrbitInf`, `AddCircle.padicOrbitInf_pos`,
  `AddCircle.padicOrbitInf_le_of_mem_padicOrbitClosure`,
  `AddCircle.ratCast_notMem_padicOrbitClosure`, `AddCircle.zero_notMem_padicOrbitClosure`,
  `AddCircle.coe_equivIco_mem_Icc_of_mem_padicOrbitClosure`,
  `AddCircle.isCompact_coe_equivIco_image_padicOrbitClosure`,
  `AddCircle.existsUnique_basePDigits_of_mem_padicOrbitClosure`.
- `\label{s4}`, `\eqref{eq:C}`, `\eqref{eq:disjoint-preimages}`:
  `AddCircle.basePCylinderSet`, `AddCircle.orbitBasePCylinder`,
  `AddCircle.lt_add_logb_inv_padicOrbitInf_of_mem_orbitBasePCylinder`,
  `AddCircle.padicReturnConst`, `AddCircle.pairwiseDisjoint_preimage_orbitBasePCylinder`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set

namespace AddCircle

/-! ### Circle multiplication map and orbit closure -/

/-- Multiplication by `p` on `UnitAddCircle`, corresponding to $T_p(y) = p y \pmod{1}$. -/
def circleMulMap (p : ℕ) : UnitAddCircle →+ UnitAddCircle := nsmulAddMonoidHom p
lemma circleMulMap_def (p : ℕ) : circleMulMap p = nsmulAddMonoidHom p := rfl
@[simp, grind =] lemma circleMulMap_apply (p : ℕ) (y : UnitAddCircle) : circleMulMap p y = p • y :=
  rfl
/-- The multiplication map `circleMulMap p` on `UnitAddCircle` is continuous. -/
@[fun_prop] theorem continuous_circleMulMap (p : ℕ) : Continuous (circleMulMap p) :=
  continuous_nsmul p
@[simp, grind =] theorem circleMulMap_iterate (p k : ℕ) (y : UnitAddCircle) :
    (circleMulMap p)^[k] y = (p ^ k) • y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, circleMulMap_apply, pow_succ', mul_smul]

/-- The closure $F_p(x) = \overline{\{T_p^k x : k \ge 0\}}$ of the forward orbit of `x` under
`circleMulMap p` on `UnitAddCircle`. -/
def padicOrbitClosure (p : ℕ) (x : UnitAddCircle) : Set UnitAddCircle :=
  closure (Set.range fun k : ℕ ↦ (circleMulMap p)^[k] x)
lemma padicOrbitClosure_def (p : ℕ) (x : UnitAddCircle) :
    padicOrbitClosure p x = closure (Set.range fun k : ℕ ↦ (circleMulMap p)^[k] x) := rfl
/-- Every iterate `(circleMulMap p)^[k] x` belongs to `padicOrbitClosure p x`. -/
theorem orbit_mem_padicOrbitClosure (p k : ℕ) (x : UnitAddCircle) :
    (circleMulMap p)^[k] x ∈ padicOrbitClosure p x := subset_closure ⟨k, rfl⟩
/-- The base point `x` belongs to its orbit closure `padicOrbitClosure p x`. -/
theorem mem_padicOrbitClosure_self (p : ℕ) (x : UnitAddCircle) : x ∈ padicOrbitClosure p x := by
  simpa using orbit_mem_padicOrbitClosure p 0 x
/-- The orbit closure `padicOrbitClosure p x` is closed in `UnitAddCircle`. -/
theorem isClosed_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) :
    IsClosed (padicOrbitClosure p x) := isClosed_closure
/-- The orbit closure `padicOrbitClosure p x` is compact in `UnitAddCircle`. -/
theorem isCompact_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) :
    IsCompact (padicOrbitClosure p x) := (isClosed_padicOrbitClosure p x).isCompact
/-- The orbit closure `padicOrbitClosure p x` is nonempty. -/
theorem nonempty_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) :
    (padicOrbitClosure p x).Nonempty := ⟨x, mem_padicOrbitClosure_self p x⟩
/-- The orbit closure `padicOrbitClosure p x` is forward-invariant under `circleMulMap p`. -/
theorem mapsTo_circleMulMap_padicOrbitClosure (p : ℕ) (x : UnitAddCircle) :
    Set.MapsTo (circleMulMap p) (padicOrbitClosure p x) (padicOrbitClosure p x) := by
  refine (?_ : Set.MapsTo (circleMulMap p) (Set.range fun k : ℕ ↦ (circleMulMap p)^[k] x)
    (Set.range fun k : ℕ ↦ (circleMulMap p)^[k] x)).closure (continuous_circleMulMap p)
  rintro _ ⟨k, rfl⟩; exact ⟨k + 1, Function.iterate_succ_apply' (circleMulMap p) k x⟩

/-! ### $p$-adic Littlewood liminf, superlevel sets, exceptional set, and bad approximability -/

/-- The individual $p$-adic Littlewood quantity $q |q|_p \|q x\|$ for $q \in \mathbb{N}$ and
$x \in \mathbb{R}/\mathbb{Z}$. -/
noncomputable def padicLittlewoodTerm (p q : ℕ) (x : UnitAddCircle) : ℝ :=
  (q : ℝ) * (p : ℝ) ^ (-(padicValNat p q : ℤ)) * ‖q • x‖
lemma padicLittlewoodTerm_def (p q : ℕ) (x : UnitAddCircle) :
    padicLittlewoodTerm p q x = (q : ℝ) * (p : ℝ) ^ (-(padicValNat p q : ℤ)) * ‖q • x‖ := rfl

@[simp, grind =] lemma padicLittlewoodTerm_zero (p : ℕ) (x : UnitAddCircle) :
    padicLittlewoodTerm p 0 x = 0 := by simp [padicLittlewoodTerm]
@[simp, grind =] lemma padicLittlewoodTerm_one (p : ℕ) (x : UnitAddCircle) :
    padicLittlewoodTerm p 1 x = ‖x‖ := by simp [padicLittlewoodTerm, padicValNat]
private lemma norm_unitAddCircle_le_half (y : UnitAddCircle) : ‖y‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero (x := y)
private lemma norm_nsmul_coe_real (q : ℕ) (ξ : ℝ) :
    ‖q • (ξ : UnitAddCircle)‖ = |(q : ℝ) * ξ - round ((q : ℝ) * ξ)| := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq]
private lemma padicLittlewoodTerm_coe (p q : ℕ) (ξ : ℝ) :
    padicLittlewoodTerm p q (ξ : UnitAddCircle) =
      (q : ℝ) * (p : ℝ) ^ (-(padicValNat p q : ℤ)) * |(q : ℝ) * ξ - round ((q : ℝ) * ξ)| := by
  rw [padicLittlewoodTerm, norm_nsmul_coe_real]
private lemma continuous_padicLittlewoodTerm (p q : ℕ) : Continuous (padicLittlewoodTerm p q) := by
  unfold padicLittlewoodTerm; fun_prop

private lemma padicLittlewoodTerm_circleMulMap_iterate {p : ℕ} (hp : 2 ≤ p) (q k : ℕ)
    (x : UnitAddCircle) :
    padicLittlewoodTerm p q ((circleMulMap p)^[k] x) = padicLittlewoodTerm p (p ^ k * q) x := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hval : padicValNat p (p ^ k * q) = padicValNat p q + k := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def]; exact multiplicity_base_pow_mul (by omega) hq k
  rw [padicLittlewoodTerm, padicLittlewoodTerm, circleMulMap_iterate, ← mul_smul,
    mul_comm q (p ^ k), hval]
  push_cast
  have hpk : (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hp0)]
  rw [neg_add, zpow_add₀ hp0]
  linear_combination (q : ℝ) * (p : ℝ) ^ (-(padicValNat p q : ℤ)) * ‖(p ^ k * q) • x‖ * (-hpk)

private lemma padicLittlewoodTerm_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (x : UnitAddCircle) :
    padicLittlewoodTerm p (p ^ k) x = ‖(p ^ k) • x‖ := by
  simpa using (padicLittlewoodTerm_circleMulMap_iterate hp 1 k x).symm

/-- Every $p$-adic Littlewood term $q |q|_p \|q x\|$ is nonnegative. -/
theorem padicLittlewoodTerm_nonneg (p q : ℕ) (x : UnitAddCircle) :
    0 ≤ padicLittlewoodTerm p q x := by unfold padicLittlewoodTerm; positivity
/-- The sequence `q ↦ padicLittlewoodTerm p q x` is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_padicLittlewoodTerm (p : ℕ) (x : UnitAddCircle) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun q : ℕ ↦ padicLittlewoodTerm p q x) :=
  Filter.isBoundedUnder_of ⟨0, fun q ↦ padicLittlewoodTerm_nonneg p q x⟩
private lemma frequently_padicLittlewoodTerm_le_half {p : ℕ} (hp : 2 ≤ p) (x : UnitAddCircle) :
    ∃ᶠ q : ℕ in Filter.atTop, padicLittlewoodTerm p q x ≤ 1 / 2 := by
  rw [Filter.frequently_atTop]
  refine fun N ↦ ⟨p ^ N, N.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp N), ?_⟩
  rw [padicLittlewoodTerm_pow hp]; exact norm_unitAddCircle_le_half _
/-- For `2 ≤ p`, the sequence `q ↦ padicLittlewoodTerm p q x` is cobounded below (frequently
at most `1 / 2` along powers `q = p ^ k`), ensuring `Filter.liminf` on `ℝ` never defaults. -/
theorem isCoboundedUnder_ge_padicLittlewoodTerm {p : ℕ} (hp : 2 ≤ p) (x : UnitAddCircle) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun q : ℕ ↦ padicLittlewoodTerm p q x) := by
  refine ⟨1 / 2, fun a ha ↦ ?_⟩
  obtain ⟨q, hq₁, hq₂⟩ := ((frequently_padicLittlewoodTerm_le_half hp x).and_eventually ha).exists
  exact hq₂.trans hq₁

/-- The $p$-adic Littlewood lower limit $m_p(x) = \liminf_{q \to \infty} q |q|_p \|q x\|$ on
`UnitAddCircle`. -/
noncomputable def padicLittlewoodLiminf (p : ℕ) (x : UnitAddCircle) : ℝ :=
  Filter.liminf (fun q : ℕ ↦ padicLittlewoodTerm p q x) Filter.atTop
lemma padicLittlewoodLiminf_def (p : ℕ) (x : UnitAddCircle) :
    padicLittlewoodLiminf p x =
      Filter.liminf (fun q : ℕ ↦ padicLittlewoodTerm p q x) Filter.atTop := rfl
/-- For `2 ≤ p`, the $p$-adic Littlewood liminf $m_p(x)$ is nonnegative. -/
theorem padicLittlewoodLiminf_nonneg {p : ℕ} (hp : 2 ≤ p) (x : UnitAddCircle) :
    0 ≤ padicLittlewoodLiminf p x :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_padicLittlewoodTerm hp x)
    (Eventually.of_forall fun q ↦ padicLittlewoodTerm_nonneg p q x)
/-- For `2 ≤ p`, the $p$-adic Littlewood liminf satisfies $m_p(x) \le 1 / 2$. -/
theorem padicLittlewoodLiminf_le_half {p : ℕ} (hp : 2 ≤ p) (x : UnitAddCircle) :
    padicLittlewoodLiminf p x ≤ 1 / 2 :=
  Filter.liminf_le_of_frequently_le (frequently_padicLittlewoodTerm_le_half hp x)
    (isBoundedUnder_ge_padicLittlewoodTerm p x)

/-- The superlevel set $L_p(\varepsilon) = \{x \in \mathbb{T} : m_p(x) \ge \varepsilon\}$. -/
def padicLittlewoodSuperlevel (p : ℕ) (ε : ℝ) : Set UnitAddCircle :=
  {x : UnitAddCircle | ε ≤ padicLittlewoodLiminf p x}
lemma padicLittlewoodSuperlevel_def (p : ℕ) (ε : ℝ) :
    padicLittlewoodSuperlevel p ε = {x : UnitAddCircle | ε ≤ padicLittlewoodLiminf p x} := rfl
@[simp, grind =] lemma mem_padicLittlewoodSuperlevel_iff {p : ℕ} {ε : ℝ} {x : UnitAddCircle} :
    x ∈ padicLittlewoodSuperlevel p ε ↔ ε ≤ padicLittlewoodLiminf p x := Iff.rfl
/-- The exceptional set $E_p = \{x \in \mathbb{T} : m_p(x) > 0\}$ of counterexamples to the
$p$-adic Littlewood conjecture on the unit circle. -/
def padicExceptionalSet (p : ℕ) : Set UnitAddCircle :=
  {x : UnitAddCircle | 0 < padicLittlewoodLiminf p x}
lemma padicExceptionalSet_def (p : ℕ) :
    padicExceptionalSet p = {x : UnitAddCircle | 0 < padicLittlewoodLiminf p x} := rfl
@[simp, grind =] lemma mem_padicExceptionalSet_iff {p : ℕ} {x : UnitAddCircle} :
    x ∈ padicExceptionalSet p ↔ 0 < padicLittlewoodLiminf p x := Iff.rfl

private lemma padicLittlewoodLiminf_le_of_mem_padicOrbitClosure {p : ℕ} (hp : 2 ≤ p)
    {x y : UnitAddCircle} (hy : y ∈ padicOrbitClosure p x) :
    padicLittlewoodLiminf p x ≤ padicLittlewoodLiminf p y := by
  refine Filter.liminf_le_of_le (isBoundedUnder_ge_padicLittlewoodTerm p x) fun a ha ↦ ?_
  refine Filter.le_liminf_of_le (isCoboundedUnder_ge_padicLittlewoodTerm hp y) ?_
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ha
  by_cases hy_orb : y ∈ Set.range fun k : ℕ ↦ (circleMulMap p)^[k] x
  · obtain ⟨k, rfl⟩ := hy_orb
    refine Filter.eventually_atTop.mpr ⟨R, fun q hq ↦ ?_⟩
    rw [padicLittlewoodTerm_circleMulMap_iterate hp]
    exact hR (p ^ k * q) (hq.trans (Nat.le_mul_of_pos_left q (Nat.one_le_pow k p (by omega))))
  · refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
    let f : ℕ → UnitAddCircle := fun k ↦ (circleMulMap p)^[k] x
    have hunion : Set.range f = f '' {k : ℕ | k < R} ∪ f '' {k : ℕ | R ≤ k} := by
      ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk⟩ ↦ (lt_or_ge k R).imp (fun h ↦ ⟨k, h, hk⟩) (fun h ↦ ⟨k, h, hk⟩), ?_⟩
      rintro (⟨k, -, hk⟩ | ⟨k, -, hk⟩) <;> exact ⟨k, hk⟩
    have hy_mem : y ∈ closure (f '' {k : ℕ | k < R}) ∪ closure (f '' {k : ℕ | R ≤ k}) := by
      rwa [padicOrbitClosure_def, hunion, closure_union] at hy
    have hy_not_left : y ∉ closure (f '' {k : ℕ | k < R}) := by
      rw [((Set.finite_lt_nat R).image f).isClosed.closure_eq]
      rintro ⟨k, -, rfl⟩; exact hy_orb ⟨k, rfl⟩
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_padicLittlewoodTerm p q))
      (hy_mem.resolve_left hy_not_left)
    rintro _ ⟨k, hkR, rfl⟩
    change a ≤ padicLittlewoodTerm p q ((circleMulMap p)^[k] x)
    rw [padicLittlewoodTerm_circleMulMap_iterate hp]
    have hkp : k ≤ p ^ k := k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp k)
    exact hR (p ^ k * q) (hkR.trans (hkp.trans (Nat.le_mul_of_pos_right (p ^ k) hq)))

/-- Quantitative orbit-closure stability: if $x \in L_p(\varepsilon)$ for a prime $p$, then the
entire orbit closure $F_p(x)$ is contained in $L_p(\varepsilon)$. -/
theorem padicOrbitClosure_subset_padicLittlewoodSuperlevel {p : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} {ε : ℝ} (hx : x ∈ padicLittlewoodSuperlevel p ε) :
    padicOrbitClosure p x ⊆ padicLittlewoodSuperlevel p ε :=
  fun _ hy ↦ hx.trans (padicLittlewoodLiminf_le_of_mem_padicOrbitClosure hp.two_le hy)

/-- Orbit-closure stability for the exceptional set: if $x \in E_p$ for a prime $p$, then
$F_p(x) \subseteq E_p$. -/
theorem padicOrbitClosure_subset_padicExceptionalSet {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : x ∈ padicExceptionalSet p) :
    padicOrbitClosure p x ⊆ padicExceptionalSet p := fun _ hy ↦
  mem_padicExceptionalSet_iff.mpr <| lt_of_lt_of_le (mem_padicExceptionalSet_iff.mp hx)
    (padicOrbitClosure_subset_padicLittlewoodSuperlevel hp
      (mem_padicLittlewoodSuperlevel_iff.mpr le_rfl) hy)

private lemma nsmul_ne_zero_of_padicLittlewoodLiminf_pos {p : ℕ} {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) {q : ℕ} (hq : 1 ≤ q) : q • x ≠ 0 := by
  intro hqx
  have hfreq : ∃ᶠ m : ℕ in Filter.atTop, padicLittlewoodTerm p m x ≤ 0 := by
    rw [Filter.frequently_atTop]
    refine fun N ↦ ⟨(N + 1) * q, (Nat.le_add_right N 1).trans
      (Nat.le_mul_of_pos_right (N + 1) hq), ?_⟩
    rw [padicLittlewoodTerm, mul_smul, hqx, smul_zero, norm_zero, mul_zero]
  exact hx.not_ge
    (Filter.liminf_le_of_frequently_le hfreq (isBoundedUnder_ge_padicLittlewoodTerm p x))

private lemma padicLittlewoodTerm_pos_of_liminf_pos {p : ℕ} (hp : 1 ≤ p) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) {q : ℕ} (hq : 1 ≤ q) :
    0 < padicLittlewoodTerm p q x := by
  have hnorm : 0 < ‖q • x‖ := norm_pos_iff.mpr (nsmul_ne_zero_of_padicLittlewoodLiminf_pos hx hq)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [padicLittlewoodTerm]; positivity

private lemma exists_pos_lower_bound_padicLittlewoodTerm {p : ℕ} (hp : 1 ≤ p) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) :
    ∃ c > (0 : ℝ), ∀ q : ℕ, 1 ≤ q → c ≤ padicLittlewoodTerm p q x := by
  have hlt : padicLittlewoodLiminf p x / 2 <
      sSup {a : ℝ | ∀ᶠ q : ℕ in Filter.atTop, a ≤ padicLittlewoodTerm p q x} := by
    change padicLittlewoodLiminf p x / 2 < padicLittlewoodLiminf p x; linarith
  have hne : {a : ℝ | ∀ᶠ q : ℕ in Filter.atTop, a ≤ padicLittlewoodTerm p q x}.Nonempty :=
    ⟨0, Eventually.of_forall fun q ↦ padicLittlewoodTerm_nonneg p q x⟩
  obtain ⟨a, ha_ev, ha_gt⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp ha_ev
  let S : Finset ℕ := Finset.Icc 1 (max R 1)
  have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right R 1⟩⟩
  let m : ℝ := S.inf' hS fun q ↦ padicLittlewoodTerm p q x
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr fun q hq ↦
    padicLittlewoodTerm_pos_of_liminf_pos hp hx (Finset.mem_Icc.mp hq).1
  refine ⟨min a m, lt_min (lt_trans (half_pos hx) ha_gt) hm_pos, fun q hq ↦ ?_⟩
  rcases le_or_gt q (max R 1) with hqR | hqR
  · exact (min_le_right a m).trans (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hq, hqR⟩))
  · exact (min_le_left a m).trans (hR q ((le_max_left R 1).trans hqR.le))

/-- Every real counterexample `ξ` to the $p$-adic Littlewood conjecture (having
`0 < padicLittlewoodLiminf p (ξ : UnitAddCircle)`) is badly approximable. -/
theorem badlyApproximable_of_padicLittlewoodLiminf_pos {p : ℕ} (hp : p.Prime) {ξ : ℝ}
    (hξ : 0 < padicLittlewoodLiminf p (ξ : UnitAddCircle)) :
    TauCeti.BadlyApproximable ξ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_padicLittlewoodTerm hp.pos hξ
  refine TauCeti.badlyApproximable_iff.mpr ⟨c, hc, fun q hq ↦ (hbound q hq).trans ?_⟩
  rw [padicLittlewoodTerm_coe]
  have hzpow : (p : ℝ) ^ (-(padicValNat p q : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_lt.le) (by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hzpow) (abs_nonneg _)

/-- For any real pair `(α, γ)`, the classical Littlewood sequence `q ↦ q ‖q α‖ ‖q γ‖` is
cobounded below along `Filter.atTop` (frequently at most `1` by Dirichlet's theorem), ensuring
`Filter.liminf` on `ℝ` never defaults. -/
theorem isCoboundedUnder_ge_classicalLittlewood (α γ : ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun q : ℕ ↦ (q : ℝ) * ‖q • (α : UnitAddCircle)‖ * ‖q • (γ : UnitAddCircle)‖) := by
  refine ⟨1, fun a ha ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
  obtain ⟨q, hq, hqN⟩ := (Real.infinite_setOf_mul_le_one α γ).exists_gt N
  exact (hN q hqN.le).trans (by simpa only [norm_nsmul_coe_real] using hq.2)

private lemma badlyApproximable_left_of_classicalLittlewood_liminf_pos (α γ : ℝ)
    (h : 0 < Filter.liminf
      (fun q : ℕ ↦ (q : ℝ) * ‖q • (α : UnitAddCircle)‖ * ‖q • (γ : UnitAddCircle)‖)
      Filter.atTop) :
    TauCeti.BadlyApproximable α := by
  let u : ℕ → ℝ := fun q ↦ (q : ℝ) * ‖q • (α : UnitAddCircle)‖ * ‖q • (γ : UnitAddCircle)‖
  have hu_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, fun q ↦ by positivity⟩
  by_contra hnot
  have hfreq_zero : ∀ ε > (0 : ℝ), ∃ᶠ q : ℕ in Filter.atTop, u q ≤ ε := by
    intro ε hε; rw [Filter.frequently_atTop]; intro N
    by_cases hα : Irrational α
    · let S : Finset ℕ := Finset.Icc 1 (max N 1)
      have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩
      have hpos_S : ∀ q ∈ S, 0 < (q : ℝ) * |(q : ℝ) * α - round ((q : ℝ) * α)| := fun q hq ↦ by
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        have hne : (q : ℝ) * α - round ((q : ℝ) * α) ≠ 0 :=
          sub_ne_zero.mpr ((hα.natCast_mul (by have := (Finset.mem_Icc.mp hq).1; omega)).ne_int _)
        exact mul_pos hq0 (abs_pos.mpr hne)
      let δ : ℝ := min ε (S.inf' hS fun q ↦ (q : ℝ) * |(q : ℝ) * α - round ((q : ℝ) * α)|)
      have hδ : 0 < δ := lt_min hε ((Finset.lt_inf'_iff hS).mpr hpos_S)
      rw [TauCeti.badlyApproximable_iff] at hnot; push Not at hnot
      obtain ⟨q, hq_pos, hq_lt⟩ := hnot δ hδ
      have hqN : N ≤ q := by
        by_contra hq_small
        have hq_mem : q ∈ S :=
          Finset.mem_Icc.mpr ⟨hq_pos, (not_le.mp hq_small).le.trans (le_max_left N 1)⟩
        exact ((min_le_right _ _).trans (Finset.inf'_le _ hq_mem)).not_gt hq_lt
      have hγ_le : ‖q • (γ : UnitAddCircle)‖ ≤ 1 :=
        (norm_unitAddCircle_le_half _).trans (by norm_num)
      refine ⟨q, hqN, ?_⟩
      have hu_le : u q ≤ (q : ℝ) * |(q : ℝ) * α - round ((q : ℝ) * α)| := by
        dsimp only [u]; rw [norm_nsmul_coe_real]
        exact mul_le_of_le_one_right (by positivity) hγ_le
      exact hu_le.trans (hq_lt.le.trans (min_le_left ε _))
    · obtain ⟨r, rfl⟩ := not_not.mp hα
      refine ⟨(N + 1) * r.den, (Nat.le_add_right N 1).trans
        (Nat.le_mul_of_pos_right (N + 1) r.den_pos), ?_⟩
      have hzero : ‖((N + 1) * r.den) • ((r : ℝ) : UnitAddCircle)‖ = 0 := by
        rw [norm_nsmul_coe_real, r.abs_den_mul_sub_round_eq_zero]
      simp [u, hzero, hε.le]
  linarith [Filter.liminf_le_of_frequently_le (hfreq_zero _ (half_pos h)) hu_bdd]

/-- If $(\alpha, \gamma) \in \mathbb{R}^2$ is a counterexample to the classical Littlewood
conjecture ($\liminf_{q \to \infty} q \|q \alpha\| \|q \gamma\| > 0$), then both $\alpha$ and
$\gamma$ are badly approximable. -/
theorem badlyApproximable_of_classicalLittlewood_liminf_pos {α γ : ℝ}
    (h : 0 < Filter.liminf
      (fun q : ℕ ↦ (q : ℝ) * ‖q • (α : UnitAddCircle)‖ * ‖q • (γ : UnitAddCircle)‖)
      Filter.atTop) :
    TauCeti.BadlyApproximable α ∧ TauCeti.BadlyApproximable γ := by
  refine ⟨badlyApproximable_left_of_classicalLittlewood_liminf_pos α γ h,
    badlyApproximable_left_of_classicalLittlewood_liminf_pos γ α ?_⟩
  have hcongr : (fun q : ℕ ↦ (q : ℝ) * ‖q • (α : UnitAddCircle)‖ * ‖q • (γ : UnitAddCircle)‖) =
      (fun q : ℕ ↦ (q : ℝ) * ‖q • (γ : UnitAddCircle)‖ * ‖q • (α : UnitAddCircle)‖) := by
    ext q; ring
  rwa [← hcongr]

/-! ### Uniform Diophantine estimate on the orbit closure and absence of rational points -/

/-- The uniform positive-denominator infimum $\beta = \inf_{q \ge 1} q |q|_p \|q x\|$ on
`UnitAddCircle`. -/
noncomputable def padicOrbitInf (p : ℕ) (x : UnitAddCircle) : ℝ :=
  ⨅ q : ℕ+, padicLittlewoodTerm p q x
lemma padicOrbitInf_def (p : ℕ) (x : UnitAddCircle) :
    padicOrbitInf p x = ⨅ q : ℕ+, padicLittlewoodTerm p q x := rfl
/-- The infimum `padicOrbitInf p x` is nonnegative. -/
theorem padicOrbitInf_nonneg (p : ℕ) (x : UnitAddCircle) : 0 ≤ padicOrbitInf p x :=
  Real.iInf_nonneg fun q ↦ padicLittlewoodTerm_nonneg p q x
/-- For every `1 ≤ q`, `padicOrbitInf p x ≤ padicLittlewoodTerm p q x`. -/
theorem padicOrbitInf_le (p : ℕ) (x : UnitAddCircle) {q : ℕ} (hq : 1 ≤ q) :
    padicOrbitInf p x ≤ padicLittlewoodTerm p q x :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun n : ℕ+ ↦ padicLittlewoodTerm_nonneg p n x⟩
    (⟨q, Nat.pos_of_ne_zero (by omega)⟩ : ℕ+)
/-- The infimum `padicOrbitInf p x` never exceeds `1 / 2`. -/
theorem padicOrbitInf_le_half (p : ℕ) (x : UnitAddCircle) : padicOrbitInf p x ≤ 1 / 2 :=
  (padicOrbitInf_le p x le_rfl).trans ((padicLittlewoodTerm_one p x).le.trans
    (norm_unitAddCircle_le_half x))
/-- If $m_p(x) > 0$ for a prime $p$, then $\beta = \inf_{q \ge 1} q |q|_p \|q x\| > 0$. -/
theorem padicOrbitInf_pos {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) : 0 < padicOrbitInf p x := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_padicLittlewoodTerm hp.pos hx
  exact lt_of_lt_of_le hc (le_ciInf fun q ↦ hbound q.1 q.2)

/-- Uniform Diophantine lower bound over the orbit closure: for a prime $p$, every $q \ge 1$, and
every $y \in F_p(x)$, one has $q |q|_p \|q y\| \ge \beta = \inf_{m \ge 1} m |m|_p \|m x\|$. -/
theorem padicOrbitInf_le_of_mem_padicOrbitClosure {p : ℕ} (hp : p.Prime) (x : UnitAddCircle)
    {q : ℕ} (hq : 1 ≤ q) {y : UnitAddCircle} (hy : y ∈ padicOrbitClosure p x) :
    padicOrbitInf p x ≤ padicLittlewoodTerm p q y := by
  refine closure_minimal ?_ (isClosed_le continuous_const (continuous_padicLittlewoodTerm p q)) hy
  rintro _ ⟨k, rfl⟩
  change padicOrbitInf p x ≤ padicLittlewoodTerm p q ((circleMulMap p)^[k] x)
  rw [padicLittlewoodTerm_circleMulMap_iterate hp.two_le]
  exact padicOrbitInf_le p x (Nat.mul_pos (pow_pos hp.pos k) hq)

/-- For a prime `p` and real `ξ`, the circle liminf `padicLittlewoodLiminf p (ξ : UnitAddCircle)`
vanishes if and only if `ξ` satisfies `TauCeti.SatisfiesPadicLittlewood p ξ`. -/
theorem padicLittlewoodLiminf_coe_eq_zero_iff_satisfiesPadicLittlewood {p : ℕ} (hp : p.Prime)
    (ξ : ℝ) :
    padicLittlewoodLiminf p (ξ : UnitAddCircle) = 0 ↔ TauCeti.SatisfiesPadicLittlewood p ξ := by
  rw [TauCeti.satisfiesPadicLittlewood_iff_forall_pos]
  refine ⟨fun h0 ε hε ↦ ?_, fun hsat ↦ ?_⟩
  · by_contra! hall
    have hinf_ge : ∀ᶠ q : ℕ in Filter.atTop, ε ≤ padicLittlewoodTerm p q (ξ : UnitAddCircle) :=
      Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ by rw [padicLittlewoodTerm_coe]; exact hall q hq⟩
    have hle : ε ≤ padicLittlewoodLiminf p (ξ : UnitAddCircle) :=
      Filter.le_liminf_of_le (isCoboundedUnder_ge_padicLittlewoodTerm hp.two_le _) hinf_ge
    linarith
  · refine le_antisymm ?_ (padicLittlewoodLiminf_nonneg hp.two_le _)
    by_contra hpos
    obtain ⟨n, hn, hlt⟩ := hsat (padicOrbitInf p (ξ : UnitAddCircle))
      (padicOrbitInf_pos hp (not_le.mp hpos))
    rw [← padicLittlewoodTerm_coe] at hlt
    exact (padicOrbitInf_le p (ξ : UnitAddCircle) hn).not_gt hlt

/-- If $m_p(x) > 0$ for a prime $p$, then $F_p(x)$ contains no rational point on the circle. -/
theorem ratCast_notMem_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) (r : ℚ) :
    ((r : ℝ) : UnitAddCircle) ∉ padicOrbitClosure p x := by
  intro hy
  have hle := padicOrbitInf_le_of_mem_padicOrbitClosure hp x r.den_pos hy
  have hden := r.abs_den_mul_sub_round_eq_zero 1; simp only [one_mul] at hden
  rw [padicLittlewoodTerm_coe, hden, mul_zero] at hle
  exact (padicOrbitInf_pos hp hx).not_ge hle

/-- In particular, if $m_p(x) > 0$ for a prime $p$, then $0 \notin F_p(x)$. -/
theorem zero_notMem_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) : (0 : UnitAddCircle) ∉ padicOrbitClosure p x := by
  simpa using ratCast_notMem_padicOrbitClosure hp hx 0

/-- Every point $y \in F_p(x)$ (with $m_p(x) > 0$) has canonical representative in `[0, 1)` lying
inside the closed subinterval $[\beta, 1 - \beta]$. -/
theorem coe_equivIco_mem_Icc_of_mem_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x y : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) (hy : y ∈ padicOrbitClosure p x) :
    (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Icc (padicOrbitInf p x) (1 - padicOrbitInf p x) := by
  set t : ℝ := (AddCircle.equivIco 1 0 y : ℝ)
  have ht_mem : t ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 y).2
  have ht1 : t < 1 := by linarith [ht_mem.2]
  have hy_eq : (t : UnitAddCircle) = y := AddCircle.coe_equivIco
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h ↦ by
    apply zero_notMem_padicOrbitClosure hp hx
    have hy0 : y = 0 := by rw [← hy_eq, ← h, QuotientAddGroup.mk_zero]
    rwa [← hy0]
  have hle : padicOrbitInf p x ≤ ‖(t : UnitAddCircle)‖ := by
    simpa [hy_eq] using padicOrbitInf_le_of_mem_padicOrbitClosure hp x le_rfl hy
  rw [UnitAddCircle.norm_eq] at hle
  have hle0 : |t - round t| ≤ t := by simpa [abs_of_pos ht_pos] using round_le t 0
  have hle1 : |t - round t| ≤ 1 - t := by
    have hsub : |t - (1 : ℝ)| = 1 - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simpa [hsub] using round_le t 1
  exact ⟨hle.trans hle0, by linarith [hle.trans hle1]⟩

/-- Every point $y \in F_p(x)$ (with $m_p(x) > 0$) has canonical `[0, 1)` representative strictly
inside `(0, 1)`. -/
theorem coe_equivIco_mem_Ioo_of_mem_padicOrbitClosure {p : ℕ} (hp : p.Prime) {x y : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) (hy : y ∈ padicOrbitClosure p x) :
    (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Ioo 0 1 := by
  have hβ : 0 < padicOrbitInf p x := padicOrbitInf_pos hp hx
  have hmem := coe_equivIco_mem_Icc_of_mem_padicOrbitClosure hp hx hy
  exact ⟨lt_of_lt_of_le hβ hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩

/-- Under `AddCircle.equivIco 1 0`, the orbit closure $F_p(x)$ (when $m_p(x) > 0$) embeds as a
compact subset of $(0, 1) \subseteq \mathbb{R}$. -/
theorem isCompact_coe_equivIco_image_padicOrbitClosure {p : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) :
    IsCompact ((fun y : UnitAddCircle ↦ (AddCircle.equivIco 1 0 y : ℝ)) ''
      padicOrbitClosure p x) := by
  refine (isCompact_padicOrbitClosure p x).image_of_continuousOn
    (continuousOn_of_forall_continuousAt fun y hy ↦ ?_)
  have hy0 : y ≠ ((0 : ℝ) : UnitAddCircle) := by
    simpa using fun h : y = 0 ↦ zero_notMem_padicOrbitClosure hp hx (h ▸ hy)
  exact continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 0 hy0)

private lemma eq_of_ofDigits_eq_of_irrational {p : ℕ} (hp : p.Prime) {t : ℝ}
    (ht_irr : ∀ r : ℚ, t ≠ (r : ℝ)) {d₁ d₂ : ℕ → Fin p}
    (hd₁ : Real.ofDigits d₁ = t) (hd₂ : Real.ofDigits d₂ = t) : d₁ = d₂ := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, d₁ k ≠ d₂ k := Function.ne_iff.mp hne
  let n : ℕ := Nat.find hex
  have hn_ne : d₁ n ≠ d₂ n := Nat.find_spec hex
  have hn_eq : ∀ i < n, d₁ i = d₂ i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  suffices ∀ (a b : ℕ → Fin p), Real.ofDigits a = t → Real.ofDigits b = t →
      (∀ i < n, a i = b i) → (a n : ℕ) < (b n : ℕ) → False by
    rcases lt_trichotomy (d₁ n : ℕ) (d₂ n : ℕ) with hlt | heq | hgt
    · exact this d₁ d₂ hd₁ hd₂ hn_eq hlt
    · exact hn_ne (Fin.ext heq)
    · exact this d₂ d₁ hd₂ hd₁ (fun i hi ↦ (hn_eq i hi).symm) hgt
  intro a b ha hb hab hlt
  have hsum_eq : ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm b i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [Real.ofDigitsTerm, hab i (Finset.mem_range.mp hi)]
  have ha' := Real.ofDigits_eq_sum_add_ofDigits a (n + 1)
  have hb' := Real.ofDigits_eq_sum_add_ofDigits b (n + 1)
  rw [Finset.sum_range_succ, ha] at ha'; rw [Finset.sum_range_succ, ← hsum_eq, hb] at hb'
  set r₁ : ℝ := Real.ofDigits fun i ↦ a (i + (n + 1))
  set r₂ : ℝ := Real.ofDigits fun i ↦ b (i + (n + 1))
  have hr₁_le : r₁ ≤ 1 := Real.ofDigits_le_one _
  have hr₂_nonneg : 0 ≤ r₂ := Real.ofDigits_nonneg _
  have hp_pow_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos (by exact_mod_cast hp.pos) (n + 1)
  have hlin : ((a n : ℕ) : ℝ) + r₁ = ((b n : ℕ) : ℝ) + r₂ := by
    refine mul_right_cancel₀ (inv_ne_zero hp_pow_pos.ne') ?_
    have hdiff := ha'.symm.trans hb'; simp only [Real.ofDigitsTerm] at hdiff; linarith
  have hab_le : ((a n : ℕ) : ℝ) + 1 ≤ ((b n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hr₂_zero : r₂ = 0 := by linarith
  let q_rat : ℚ := ∑ i ∈ Finset.range (n + 1), ((b i : ℕ) : ℚ) / (p : ℚ) ^ (i + 1)
  have ht_rat : t = (q_rat : ℝ) := by
    have hb_full := Real.ofDigits_eq_sum_add_ofDigits b (n + 1)
    rw [hb, show Real.ofDigits (fun i ↦ b (i + (n + 1))) = r₂ from rfl, hr₂_zero, mul_zero,
      add_zero] at hb_full
    rw [hb_full]; simp only [q_rat, Real.ofDigitsTerm, div_eq_mul_inv, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
  exact ht_irr q_rat ht_rat

/-- Every point $y \in F_p(x)$ (for prime $p$ and $m_p(x) > 0$) has a unique base-$p$ expansion
$\sum_{k = 0}^\infty d_k / p^{k + 1}$ representing its canonical coordinate in $(0, 1)$. -/
theorem existsUnique_basePDigits_of_mem_padicOrbitClosure {p : ℕ} (hp : p.Prime)
    {x y : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x)
    (hy : y ∈ padicOrbitClosure p x) :
    ∃! d : ℕ → Fin p,
      HasSum (fun k : ℕ ↦ ((d k : ℕ) : ℝ) / (p : ℝ) ^ (k + 1))
        (AddCircle.equivIco 1 0 y : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set t : ℝ := (AddCircle.equivIco 1 0 y : ℝ)
  have ht_Ico : t ∈ Set.Ico 0 1 :=
    Ioo_subset_Ico_self (coe_equivIco_mem_Ioo_of_mem_padicOrbitClosure hp hx hy)
  have hterm_eq : ∀ d : ℕ → Fin p,
      (fun k : ℕ ↦ ((d k : ℕ) : ℝ) / (p : ℝ) ^ (k + 1)) = Real.ofDigitsTerm d := fun d ↦ by
    ext k; simp [Real.ofDigitsTerm, div_eq_mul_inv]
  refine ⟨Real.digits t p, ?_, fun d hd ↦ ?_⟩
  · dsimp only; rw [hterm_eq]; exact Real.hasSum_ofDigitsTerm_digits t hp.one_lt ht_Ico
  · dsimp only at hd; rw [hterm_eq] at hd
    have hd_val : Real.ofDigits d = t := by simpa [Real.ofDigits] using hd.tsum_eq
    have hdig_val : Real.ofDigits (Real.digits t p) = t := Real.ofDigits_digits hp.one_lt ht_Ico
    refine eq_of_ofDigits_eq_of_irrational hp (fun r hr ↦ ?_) hd_val hdig_val
    have hy_eq : (t : UnitAddCircle) = y := AddCircle.coe_equivIco
    exact ratCast_notMem_padicOrbitClosure hp hx r (by rwa [← hr, hy_eq])

/-! ### Base-$p$ cylinders, return times, and disjoint preimages -/

/-- The natural-number index $\sum_{j = 0}^{n - 1} w_j p^{n - 1 - j} \in \{0, \dots, p^n - 1\}$ of a
base-$p$ word `w : Fin n → Fin p`. -/
def basePNatIndex (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : ℕ :=
  ∑ j : Fin n, (w j : ℕ) * p ^ (n - 1 - (j : ℕ))
lemma basePNatIndex_def (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    basePNatIndex p w = ∑ j : Fin n, (w j : ℕ) * p ^ (n - 1 - (j : ℕ)) := rfl
@[simp, grind =] lemma basePNatIndex_zero (p : ℕ) (w : Fin 0 → Fin p) : basePNatIndex p w = 0 := by
  simp [basePNatIndex]

private lemma basePNatIndex_succ (p n : ℕ) (w : Fin (n + 1) → Fin p) :
    basePNatIndex p w = basePNatIndex p (w ∘ Fin.castSucc) * p + (w (Fin.last n) : ℕ) := by
  rw [basePNatIndex, Fin.sum_univ_castSucc, basePNatIndex, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < n := i.2
    have hexp : n + 1 - 1 - (i.castSucc : ℕ) = n - 1 - (i : ℕ) + 1 := by
      rw [Fin.val_castSucc]; omega
    rw [Function.comp_apply, hexp, pow_succ, mul_assoc]
  · simp

/-- The base-$p$ natural index of a word `w : Fin n → Fin p` is strictly less than `p ^ n`. -/
theorem basePNatIndex_lt_pow (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : basePNatIndex p w < p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [basePNatIndex_succ, pow_succ]
    have h1 : basePNatIndex p (w ∘ Fin.castSucc) + 1 ≤ p ^ n := ih (w ∘ Fin.castSucc)
    have h2 : (w (Fin.last n) : ℕ) < p := (w (Fin.last n)).2
    have hlt : basePNatIndex p (w ∘ Fin.castSucc) * p + (w (Fin.last n) : ℕ) <
        (basePNatIndex p (w ∘ Fin.castSucc) + 1) * p := by
      rw [Nat.add_one_mul]; omega
    exact hlt.trans_le (Nat.mul_le_mul_right p h1)

/-- For `2 ≤ p`, base-$p$ words `Fin n → Fin p` are in canonical bijection with `Fin (p ^ n)` via
`basePNatIndex p`. -/
def basePNatIndexEquiv {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : (Fin n → Fin p) ≃ Fin (p ^ n) where
  toFun w := ⟨basePNatIndex p w, basePNatIndex_lt_pow p w⟩
  invFun m j := ⟨(m.1 / p ^ (n - 1 - (j : ℕ))) % p, Nat.mod_lt _ (by omega)⟩
  left_inv w := by
    have hp0 : 0 < p := by omega
    induction n with
    | zero => ext j; exact Fin.elim0 j
    | succ n ih =>
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [basePNatIndex_succ, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt (w (Fin.last n)).2]
      · dsimp only; have hi : (i : ℕ) < n := i.2
        have hexp : n + 1 - 1 - (i.castSucc : ℕ) = n - 1 - (i : ℕ) + 1 := by
          rw [Fin.val_castSucc]; omega
        rw [hexp, pow_succ, mul_comm _ p, ← Nat.div_div_eq_div_mul, basePNatIndex_succ,
          mul_comm _ p, Nat.mul_add_div hp0, Nat.div_eq_of_lt (w (Fin.last n)).2, add_zero]
        exact congr_arg Fin.val (congr_fun (ih (w ∘ Fin.castSucc)) i)
  right_inv m := by
    have hp0 : 0 < p := by omega
    induction n with
    | zero => apply Fin.ext; have hm : m.1 < 1 := m.2; simp only [basePNatIndex_zero]; omega
    | succ n ih =>
      apply Fin.ext; dsimp only; rw [basePNatIndex_succ]
      let m' : Fin (p ^ n) :=
        ⟨m.1 / p, (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [pow_succ] using m.2)⟩
      have hfun : ((fun j : Fin (n + 1) ↦
          (⟨(m.1 / p ^ (n + 1 - 1 - (j : ℕ))) % p, Nat.mod_lt _ hp0⟩ : Fin p)) ∘ Fin.castSucc) =
          fun i : Fin n ↦ ⟨(m'.1 / p ^ (n - 1 - (i : ℕ))) % p, Nat.mod_lt _ hp0⟩ := by
        ext i; dsimp only [Function.comp_apply, m']; have hi : (i : ℕ) < n := i.2
        have hexp : n + 1 - 1 - (i.castSucc : ℕ) = n - 1 - (i : ℕ) + 1 := by
          rw [Fin.val_castSucc]; omega
        rw [hexp, pow_succ p (n - 1 - (i : ℕ)), mul_comm _ p, ← Nat.div_div_eq_div_mul]
      rw [hfun]; have hih := congr_arg Fin.val (ih m'); dsimp only [m'] at hih; rw [hih]
      simpa [Nat.mul_comm] using Nat.div_add_mod m.1 p

@[simp, grind =] lemma coe_basePNatIndexEquiv_apply {p : ℕ} (hp : 2 ≤ p) (n : ℕ)
    (w : Fin n → Fin p) : ((basePNatIndexEquiv hp n w : Fin (p ^ n)) : ℕ) = basePNatIndex p w := rfl
@[simp, grind =] lemma basePNatIndexEquiv_symm_apply {p : ℕ} (hp : 2 ≤ p) (n : ℕ)
    (m : Fin (p ^ n)) (j : Fin n) :
    ((basePNatIndexEquiv hp n).symm m j : ℕ) = (m.1 / p ^ (n - 1 - (j : ℕ))) % p := rfl

/-- Left endpoint $\sum_{j = 0}^{n - 1} w_j p^{-(j + 1)} = (\mathrm{basePNatIndex}\ p\ w) / p^n$ of
the base-$p$ cylinder of word `w`. -/
noncomputable def basePVal (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : ℝ :=
  (basePNatIndex p w : ℝ) / (p : ℝ) ^ n
lemma basePVal_def (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    basePVal p w = (basePNatIndex p w : ℝ) / (p : ℝ) ^ n := rfl

/-- The base-$p$ cylinder on `UnitAddCircle` associated with a word `w : Fin n → Fin p`, consisting
of all points whose canonical `[0, 1)` coordinate lies in `[basePVal p w, basePVal p w + p ^ (-n))`.
-/
def basePCylinderSet (p : ℕ) {n : ℕ} (w : Fin n → Fin p) : Set UnitAddCircle :=
  {y : UnitAddCircle |
    (AddCircle.equivIco 1 0 y : ℝ) ∈ Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n)}
lemma basePCylinderSet_def (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    basePCylinderSet p w = {y : UnitAddCircle |
      (AddCircle.equivIco 1 0 y : ℝ) ∈
        Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n)} := rfl
@[simp, grind =] lemma mem_basePCylinderSet_iff {p n : ℕ} {w : Fin n → Fin p}
    {y : UnitAddCircle} : y ∈ basePCylinderSet p w ↔
      (AddCircle.equivIco 1 0 y : ℝ) ∈
        Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n) := Iff.rfl

/-- The relative base-$p$ cylinder $[w]$ on the orbit closure $F_p(x)$. -/
def orbitBasePCylinder (p : ℕ) (x : UnitAddCircle) {n : ℕ} (w : Fin n → Fin p) :
    Set UnitAddCircle := basePCylinderSet p w ∩ padicOrbitClosure p x
lemma orbitBasePCylinder_def (p : ℕ) (x : UnitAddCircle) {n : ℕ} (w : Fin n → Fin p) :
    orbitBasePCylinder p x w = basePCylinderSet p w ∩ padicOrbitClosure p x := rfl
@[simp, grind =] lemma mem_orbitBasePCylinder_iff {p n : ℕ} {x : UnitAddCircle}
    {w : Fin n → Fin p} {y : UnitAddCircle} :
    y ∈ orbitBasePCylinder p x w ↔
      y ∈ basePCylinderSet p w ∧ y ∈ padicOrbitClosure p x := Iff.rfl
/-- Every base-$p$ cylinder `basePCylinderSet p w` is Borel-measurable in `UnitAddCircle`. -/
theorem measurableSet_basePCylinderSet (p : ℕ) {n : ℕ} (w : Fin n → Fin p) :
    MeasurableSet (basePCylinderSet p w) :=
  measurableSet_Ico.preimage <|
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
/-- Every relative cylinder `orbitBasePCylinder p x w` on the orbit closure is Borel-measurable in
`UnitAddCircle`. -/
theorem measurableSet_orbitBasePCylinder (p : ℕ) (x : UnitAddCircle) {n : ℕ} (w : Fin n → Fin p) :
    MeasurableSet (orbitBasePCylinder p x w) :=
  (measurableSet_basePCylinderSet p w).inter (isClosed_padicOrbitClosure p x).measurableSet

/-- For `2 ≤ p`, the base-$p$ cylinders of order `n` partition `UnitAddCircle`: their union is
`Set.univ`. -/
theorem iUnion_basePCylinderSet_eq_univ {p n : ℕ} (hp : 2 ≤ p) :
    ⋃ w : Fin n → Fin p, basePCylinderSet p w = Set.univ := by
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by positivity) n
  ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_basePCylinderSet_iff]
  set t : ℝ := (AddCircle.equivIco 1 0 y : ℝ)
  have ht_mem : t ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 y).2
  have ht0 : 0 ≤ t * (p : ℝ) ^ n := mul_nonneg ht_mem.1 hpn.le
  have ht1 : t * (p : ℝ) ^ n < ((p ^ n : ℕ) : ℝ) := by
    push_cast; have ht_lt : t < 1 := by linarith [ht_mem.2]
    exact (mul_lt_mul_of_pos_right ht_lt hpn).trans_eq (one_mul _)
  let m : ℕ := ⌊t * (p : ℝ) ^ n⌋₊
  have hm_lt : m < p ^ n := (Nat.floor_lt ht0).mpr ht1
  let w : Fin n → Fin p := (basePNatIndexEquiv hp n).symm ⟨m, hm_lt⟩
  have hw_idx : basePNatIndex p w = m :=
    congr_arg Fin.val ((basePNatIndexEquiv hp n).apply_symm_apply ⟨m, hm_lt⟩)
  refine ⟨w, ?_, ?_⟩
  · rw [basePVal, hw_idx, div_le_iff₀ hpn]; exact Nat.floor_le ht0
  · rw [basePVal, hw_idx, ← add_div, lt_div_iff₀ hpn]; exact Nat.lt_floor_add_one _

/-- For `2 ≤ p`, the relative base-$p$ cylinders of order `n` cover `padicOrbitClosure p x`. -/
theorem iUnion_orbitBasePCylinder_eq {p n : ℕ} (hp : 2 ≤ p) (x : UnitAddCircle) :
    ⋃ w : Fin n → Fin p, orbitBasePCylinder p x w = padicOrbitClosure p x := by
  simp_rw [orbitBasePCylinder_def, ← Set.iUnion_inter, iUnion_basePCylinderSet_eq_univ hp,
    Set.univ_inter]

/-- Distinct words of length `n` define disjoint base-$p$ cylinders on `UnitAddCircle`. -/
theorem pairwiseDisjoint_basePCylinderSet {p n : ℕ} (hp : 2 ≤ p) :
    (Set.univ : Set (Fin n → Fin p)).PairwiseDisjoint (basePCylinderSet p) := by
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by positivity) n
  suffices ∀ {w₁ w₂ : Fin n → Fin p}, basePNatIndex p w₁ < basePNatIndex p w₂ →
      Disjoint (basePCylinderSet p w₁) (basePCylinderSet p w₂) by
    intro w₁ _ w₂ _ hw; change Disjoint (basePCylinderSet p w₁) (basePCylinderSet p w₂)
    have hne : basePNatIndex p w₁ ≠ basePNatIndex p w₂ := fun h ↦
      hw ((basePNatIndexEquiv hp n).injective (Fin.ext h))
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ this h) (fun h ↦ (this h).symm)
  intro w₁ w₂ hlt; rw [Set.disjoint_left]; intro y hy₁ hy₂
  have hle : ((basePNatIndex p w₁ : ℝ) + 1) / (p : ℝ) ^ n ≤
      (basePNatIndex p w₂ : ℝ) / (p : ℝ) ^ n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpn.le
  have h1 : (AddCircle.equivIco 1 0 y : ℝ) < ((basePNatIndex p w₁ : ℝ) + 1) / (p : ℝ) ^ n := by
    simpa [basePVal, add_div] using hy₁.2
  have h2 : (basePNatIndex p w₂ : ℝ) / (p : ℝ) ^ n ≤ (AddCircle.equivIco 1 0 y : ℝ) := by
    simpa [basePVal] using hy₂.1
  linarith

/-- Any two points belonging to the same base-$p$ cylinder of order `n` have circle distance at most
`p ^ (-n)`. -/
theorem norm_sub_le_of_mem_basePCylinderSet {p n : ℕ} (hp : 2 ≤ p) {w : Fin n → Fin p}
    {y₁ y₂ : UnitAddCircle} (hy₁ : y₁ ∈ basePCylinderSet p w)
    (hy₂ : y₂ ∈ basePCylinderSet p w) :
    ‖y₁ - y₂‖ ≤ 1 / (p : ℝ) ^ n := by
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Nat.zero_lt_of_lt hp)) n
  set t₁ : ℝ := (AddCircle.equivIco 1 0 y₁ : ℝ)
  set t₂ : ℝ := (AddCircle.equivIco 1 0 y₂ : ℝ)
  have heq : y₁ - y₂ = ((t₁ - t₂ : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco, AddCircle.coe_equivIco]
  have hnorm : ‖((t₁ - t₂ : ℝ) : UnitAddCircle)‖ ≤ |t₁ - t₂| := by
    rw [UnitAddCircle.norm_eq]; simpa using round_le (t₁ - t₂) 0
  rw [heq]; refine hnorm.trans ?_
  rw [le_div_iff₀ hpn, ← abs_of_pos hpn, ← abs_mul, sub_mul, abs_le]
  have h1a : (basePNatIndex p w : ℝ) ≤ t₁ * (p : ℝ) ^ n := (div_le_iff₀ hpn).mp hy₁.1
  have h1b : t₁ * (p : ℝ) ^ n < (basePNatIndex p w : ℝ) + 1 := by
    have h := hy₁.2; rwa [basePVal, ← add_div, lt_div_iff₀ hpn] at h
  have h2a : (basePNatIndex p w : ℝ) ≤ t₂ * (p : ℝ) ^ n := (div_le_iff₀ hpn).mp hy₂.1
  have h2b : t₂ * (p : ℝ) ^ n < (basePNatIndex p w : ℝ) + 1 := by
    have h := hy₂.2; rwa [basePVal, ← add_div, lt_div_iff₀ hpn] at h
  constructor <;> linarith

/-- Any closed real interval `[a, b]` of length at most `p ^ (-n)` intersects at most `3` half-open
base-$p$ cylinder intervals of order `n`. -/
theorem card_basePCylinder_inter_Icc_le_three {p : ℕ} (hp : 2 ≤ p) (n : ℕ) {a b : ℝ}
    [DecidablePred fun w : Fin n → Fin p ↦
      (Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n) ∩ Set.Icc a b).Nonempty]
    (hab : b - a ≤ 1 / (p : ℝ) ^ n) :
    (Finset.univ.filter fun w : Fin n → Fin p ↦
      (Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n) ∩ Set.Icc a b).Nonempty).card ≤
      3 := by
  let S : Finset (Fin n → Fin p) := Finset.univ.filter fun w ↦
    (Set.Ico (basePVal p w) (basePVal p w + 1 / (p : ℝ) ^ n) ∩ Set.Icc a b).Nonempty
  change S.card ≤ 3
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  classical
  have hf_inj : Function.Injective (basePNatIndex p (n := n)) := fun _ _ h ↦
    (basePNatIndexEquiv hp n).injective (Fin.ext h)
  let m₀ : ℕ := (S.image (basePNatIndex p)).min' (hS.image _)
  obtain ⟨w₀, hw₀S, hw₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image (basePNatIndex p)) _)
  obtain ⟨x₀, hx₀_cyl, hx₀_ab⟩ := (Finset.mem_filter.mp hw₀S).2
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Nat.zero_lt_of_lt hp)) n
  have ha_lt : a * (p : ℝ) ^ n < (m₀ : ℝ) + 1 := by
    have hx₀_lt : x₀ < ((m₀ : ℝ) + 1) / (p : ℝ) ^ n := by
      simpa [basePVal, hw₀_eq, add_div] using hx₀_cyl.2
    exact (lt_div_iff₀ hpn).mp (lt_of_le_of_lt hx₀_ab.1 hx₀_lt)
  have hab' : (b - a) * (p : ℝ) ^ n ≤ 1 := (le_div_iff₀ hpn).mp hab
  have hsub : S.image (basePNatIndex p) ⊆ Finset.Icc m₀ (m₀ + 1) := by
    intro m hm; refine Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hm, ?_⟩
    obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_image.mp hm
    obtain ⟨x, hx_cyl, hx_ab⟩ := (Finset.mem_filter.mp hwS).2
    have h1 : (m : ℝ) / (p : ℝ) ^ n ≤ x := by simpa [basePVal, hw_eq] using hx_cyl.1
    have hm_le : (m : ℝ) ≤ b * (p : ℝ) ^ n := (div_le_iff₀ hpn).mp (h1.trans hx_ab.2)
    have hm_lt : (m : ℝ) < ((m₀ + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hm_nat : m < m₀ + 2 := Nat.cast_lt.mp hm_lt; omega
  calc
    S.card = (S.image (basePNatIndex p)).card := (Finset.card_image_of_injective S hf_inj).symm
    _ ≤ (Finset.Icc m₀ (m₀ + 1)).card := Finset.card_le_card hsub
    _ ≤ 3 := by rw [Nat.card_Icc]; omega

/-- Return-time lower bound for cylinders on the orbit closure: if $y \in F_p(x)$ (with $m_p(x) > 0$
and $p$ prime), $d \ge 1$, and both $y$ and $T_p^d y$ lie in the same order-$n$ cylinder `[w]`, then
$n < d + \log_p(1 / \beta)$. -/
theorem lt_add_logb_inv_padicOrbitInf_of_mem_orbitBasePCylinder {p n d : ℕ} (hp : p.Prime)
    {x y : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) (hy : y ∈ padicOrbitClosure p x)
    (hd : 1 ≤ d) {w : Fin n → Fin p} (hyw : y ∈ orbitBasePCylinder p x w)
    (hdyw : (circleMulMap p)^[d] y ∈ orbitBasePCylinder p x w) :
    (n : ℝ) < (d : ℝ) + Real.logb p (1 / padicOrbitInf p x) := by
  have hβ : 0 < padicOrbitInf p x := padicOrbitInf_pos hp hx
  have hpd_ge_two : 2 ≤ p ^ d :=
    (Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left hp.two_le d)
  let q : ℕ := p ^ d - 1
  have hq1 : 1 ≤ q := by omega
  have hq_add : q + 1 = p ^ d := Nat.sub_add_cancel (by omega)
  have hnot_dvd : ¬ p ∣ q := fun hdvd ↦ by
    have hdvd_pd : p ∣ p ^ d := dvd_pow_self p (by omega)
    rw [← hq_add] at hdvd_pd; exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp hdvd_pd)
  have hval : padicValNat p q = 0 := by simp [padicValNat, Nat.maxPowDvdDiv_of_not_dvd hnot_dvd]
  have hqy : q • y = (circleMulMap p)^[d] y - y :=
    eq_sub_of_add_eq (by rw [← succ_nsmul, hq_add, circleMulMap_iterate])
  have hβ_le : padicOrbitInf p x ≤ ((p : ℝ) ^ d - 1) * ‖(circleMulMap p)^[d] y - y‖ := by
    have h := padicOrbitInf_le_of_mem_padicOrbitClosure hp x hq1 hy
    have h1 : 1 ≤ p ^ d := by omega
    have hq_cast : (q : ℝ) = (p : ℝ) ^ d - 1 := by simp [q, Nat.cast_sub h1]
    simpa [padicLittlewoodTerm, hval, hqy, hq_cast] using h
  have hdist : ‖(circleMulMap p)^[d] y - y‖ ≤ 1 / (p : ℝ) ^ n :=
    norm_sub_le_of_mem_basePCylinderSet hp.two_le hdyw.1 hyw.1
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.pos) n
  have hpd_sub_nonneg : 0 ≤ (p : ℝ) ^ d - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast (show 1 ≤ p ^ d by omega)
    linarith
  have hβ_lt : padicOrbitInf p x < (p : ℝ) ^ d * (1 / (p : ℝ) ^ n) :=
    (hβ_le.trans (mul_le_mul_of_nonneg_left hdist hpd_sub_nonneg)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (one_div_pos.mpr hpn_pos))
  have hpow_lt : (p : ℝ) ^ n < (p : ℝ) ^ d * (1 / padicOrbitInf p x) := by
    rw [mul_one_div, lt_div_iff₀ hβ]; rw [mul_one_div] at hβ_lt
    linarith [(lt_div_iff₀ hpn_pos).mp hβ_lt]
  have hp_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlog := Real.logb_lt_logb hp_gt_one hpn_pos hpow_lt
  have hpd_ne : (p : ℝ) ^ d ≠ 0 := (pow_pos (by exact_mod_cast hp.pos) d).ne'
  have hinv_ne : 1 / padicOrbitInf p x ≠ 0 := (one_div_pos.mpr hβ).ne'
  rw [Real.logb_pow, Real.logb_self_eq_one hp_gt_one, mul_one,
    Real.logb_mul hpd_ne hinv_ne, Real.logb_pow, Real.logb_self_eq_one hp_gt_one, mul_one] at hlog
  exact hlog

/-- The return-time offset constant $C = \lceil \log_p(1 / \beta) \rceil \in \mathbb{N}$ for
$x \in \mathbb{T}$. -/
noncomputable def padicReturnConst (p : ℕ) (x : UnitAddCircle) : ℕ :=
  Nat.ceil (Real.logb p (1 / padicOrbitInf p x))
lemma padicReturnConst_def (p : ℕ) (x : UnitAddCircle) :
    padicReturnConst p x = Nat.ceil (Real.logb p (1 / padicOrbitInf p x)) := rfl
/-- The logarithmic bound `Real.logb p (1 / padicOrbitInf p x)` never exceeds
`padicReturnConst p x`. -/
theorem logb_inv_padicOrbitInf_le_padicReturnConst (p : ℕ) (x : UnitAddCircle) :
    Real.logb p (1 / padicOrbitInf p x) ≤ padicReturnConst p x := Nat.le_ceil _
/-- If $p$ is prime and $m_p(x) > 0$, then $C = \lceil \log_p(1 / \beta) \rceil \ge 1$. -/
theorem one_le_padicReturnConst {p : ℕ} (hp : p.Prime) {x : UnitAddCircle}
    (hx : 0 < padicLittlewoodLiminf p x) : 1 ≤ padicReturnConst p x := by
  have hβ_pos : 0 < padicOrbitInf p x := padicOrbitInf_pos hp hx
  have hinv_gt_one : 1 < 1 / padicOrbitInf p x := by
    rw [lt_div_iff₀ hβ_pos]; linarith [padicOrbitInf_le_half p x]
  have hlog_pos : 0 < Real.logb p (1 / padicOrbitInf p x) :=
    Real.logb_pos (by exact_mod_cast hp.one_lt) hinv_gt_one
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hlog_pos).ne'

/-- For every prime $p$, $m_p(x) > 0$, and every word `w` of length `n > C`, the `n - C + 1`
relative preimages $T_p^{-i}([w]) \cap F_p(x)$ ($0 \le i \le n - C$) are pairwise disjoint subsets
of $F_p(x)$. -/
theorem pairwiseDisjoint_preimage_orbitBasePCylinder {p n : ℕ} (hp : p.Prime)
    {x : UnitAddCircle} (hx : 0 < padicLittlewoodLiminf p x) (hn : padicReturnConst p x < n)
    (w : Fin n → Fin p) :
    (Set.Iic (n - padicReturnConst p x)).PairwiseDisjoint
      (fun i : ℕ ↦ (circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x) := by
  suffices ∀ {i j : ℕ}, i ≤ n - padicReturnConst p x → j ≤ n - padicReturnConst p x → i < j →
      Disjoint ((circleMulMap p)^[i] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x)
        ((circleMulMap p)^[j] ⁻¹' orbitBasePCylinder p x w ∩ padicOrbitClosure p x) by
    intro i hi j hj hij
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ this hi hj h) (fun h ↦ (this hj hi h).symm)
  intro i j _ hj hij; rw [Set.disjoint_left]; intro z hzi hzj
  let d : ℕ := j - i; have hd : 1 ≤ d := by omega
  have hdi : d + i = j := Nat.sub_add_cancel hij.le
  have hdy_cyl : (circleMulMap p)^[d] ((circleMulMap p)^[i] z) ∈ orbitBasePCylinder p x w := by
    rw [← Function.iterate_add_apply, hdi]; exact hzj.1
  have hlt := lt_add_logb_inv_padicOrbitInf_of_mem_orbitBasePCylinder hp hx hzi.1.2 hd hzi.1 hdy_cyl
  have hd_le : (d : ℝ) ≤ (n : ℝ) - (padicReturnConst p x : ℝ) := by
    have hnat : d ≤ n - padicReturnConst p x := Nat.sub_le_of_le_add (by omega)
    have hcast : (d : ℝ) ≤ ((n - padicReturnConst p x : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hn.le] at hcast
  linarith [logb_inv_padicOrbitInf_le_padicReturnConst p x]

end AddCircle
