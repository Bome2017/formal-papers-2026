module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bourama Toni, "Beyond Archimedean
   Intelligence: Toward an Intrinsic p-Adic Theory of Learning", arXiv:2607.14562,
   https://arxiv.org/abs/2607.14562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Finite Truncated $p$-Adic Quotient Space $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$

This module formalizes the finite truncated computation space
$\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$ (`PadicLearning.TruncSpace p N`), its canonical
quotient ultrametric $d_N$ (`PadicLearning.truncDist`), its finite hierarchy of closed ultrametric
balls $\mathcal{B}_N$ (`PadicLearning.truncBall` and `PadicLearning.truncBallFamily`), and the
canonical truncation projection $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$
(`PadicLearning.truncProj`), establishing exact preservation of ball inclusions, separations, and
digit prefixes through depth $N$.

## Main declarations

- `PadicLearning.TruncSpace`, `PadicLearning.TruncSpace.instCommRing`,
  `PadicLearning.TruncSpace.instFintype`, `PadicLearning.TruncSpace.instUniqueZero`: the finite
  truncated ring $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$ of cardinality $p^N$.
- `PadicLearning.truncDist`, `PadicLearning.TruncSpace.instMetricSpace`,
  `PadicLearning.TruncSpace.instIsUltrametricDist`, `PadicLearning.TruncSpace.instDiscreteTopology`,
  `PadicLearning.TruncSpace.instCompleteSpace`, `PadicLearning.TruncSpace.instMeasurableSpace`,
  `PadicLearning.TruncSpace.instBorelSpace`: the canonical quotient ultrametric
  $d_N(x, y) = p^{-v_p(x - y)}$ (and $0$ for $x = y$), its discrete compact complete ultrametric
  topology, and its discrete Borel measurable structure.
- `PadicLearning.truncProj`, `PadicLearning.truncProjRingHom`,
  `PadicLearning.truncProj_eq_sum_digits`, `PadicLearning.truncProj_surjective`,
  `PadicLearning.truncProj_continuous`, `PadicLearning.truncProj_measurable`,
  `PadicLearning.dist_truncProj_le`, `PadicLearning.dist_truncProj_eq_of_ne`,
  `PadicLearning.dist_truncProj_eq_ite`: the canonical truncation $\pi_N : \mathbb{Z}_p \to
  \mathbb{X}_N$, its base-$p$ partial-sum formula, regularity, and distance identities.
- `PadicLearning.truncBall`, `PadicLearning.truncBallFamily`, `PadicLearning.truncBall_eq_coset`,
  `PadicLearning.truncProj_preimage_truncBall`, `PadicLearning.truncProj_image_closedBall`,
  `PadicLearning.truncBall_eq_singleton_self`, `PadicLearning.card_truncBall`,
  `PadicLearning.truncBall_depth_unique`, `PadicLearning.truncProj_image_closedBall_subset_iff`,
  `PadicLearning.truncProj_image_closedBall_ssubset_iff`,
  `PadicLearning.truncProj_image_closedBall_disjoint_iff`,
  `PadicLearning.truncProj_mem_truncBall_iff_forall_digit_eq`: closed ultrametric balls on
  $\mathbb{X}_N$, coset and cardinality formulas, depth uniqueness, and preservation of ball
  inclusions, disjointness, and prefix agreement under $\pi_N$ through depth $N$.

## Source correspondence

- `main.tex` (`arXiv:2607.14562`):
  - Section 4.2 (`\label{prop:prefix}`, lines 278--335): `PadicLearning.truncProj_eq_iff_dist_le`,
    `PadicLearning.truncProj_preimage_truncBall`, `PadicLearning.truncProj_image_closedBall`,
    `PadicLearning.truncBall_eq_coset`, `PadicLearning.truncProj_image_closedBall_subset_iff`,
    `PadicLearning.truncProj_image_closedBall_ssubset_iff`,
    `PadicLearning.truncProj_image_closedBall_disjoint_iff`,
    `PadicLearning.truncProj_mem_truncBall_iff_forall_digit_eq`,
    `PadicLearning.truncProj_eq_iff_forall_digit_eq`.
  - Section 8 (lines 440--460): `PadicLearning.TruncSpace`, `PadicLearning.truncDist`,
    `PadicLearning.truncProj`, `PadicLearning.truncProj_eq_sum_digits`, `PadicLearning.truncBall`,
    `PadicLearning.truncBallFamily`, `PadicLearning.card_truncBall`,
    `PadicLearning.truncBall_depth_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology

namespace PadicLearning

section TruncSpaceCarrier

/-- The finite truncated $p$-adic quotient space $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$,
wrapping `ZMod (p ^ N)` to carry the canonical quotient ultrametric and Borel structures without
creating orphan instances on `ZMod`. -/
@[ext]
structure TruncSpace (p N : ℕ) where
  /-- Underlying residue class in `ZMod (p ^ N)`. -/
  val : ZMod (p ^ N)
  deriving DecidableEq, Inhabited

namespace TruncSpace

/-- Canonical bijection between `TruncSpace p N` and `ZMod (p ^ N)`. -/
def valEquiv (p N : ℕ) : TruncSpace p N ≃ ZMod (p ^ N) where
  toFun := TruncSpace.val
  invFun := TruncSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem valEquiv_apply {p N : ℕ} (x : TruncSpace p N) : valEquiv p N x = x.val := rfl

@[simp, grind =]
theorem valEquiv_symm_apply {p N : ℕ} (z : ZMod (p ^ N)) : (valEquiv p N).symm z = ⟨z⟩ := rfl

/-- Canonical commutative ring structure on `TruncSpace p N` lifted from `ZMod (p ^ N)`. -/
instance instCommRing (p N : ℕ) : CommRing (TruncSpace p N) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact zero_nsmul x.val
  nsmul_succ n x := by ext; exact succ_nsmul x.val n
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := by ext; exact zero_zsmul x.val
  zsmul_succ' n x := by ext; exact (ZMod.commRing (p ^ N)).zsmul_succ' n x.val
  zsmul_neg' n x := by ext; exact (ZMod.commRing (p ^ N)).zsmul_neg' n x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  mul x y := ⟨x.val * y.val⟩
  left_distrib x y z := by ext; exact left_distrib x.val y.val z.val
  right_distrib x y z := by ext; exact right_distrib x.val y.val z.val
  zero_mul x := by ext; exact zero_mul x.val
  mul_zero x := by ext; exact mul_zero x.val
  mul_assoc x y z := by ext; exact mul_assoc x.val y.val z.val
  one := ⟨1⟩
  one_mul x := by ext; exact one_mul x.val
  mul_one x := by ext; exact mul_one x.val
  npow n x := ⟨x.val ^ n⟩
  npow_zero x := by ext; exact pow_zero x.val
  npow_succ n x := by ext; exact pow_succ x.val n
  natCast n := ⟨n⟩
  natCast_zero := by ext; exact Nat.cast_zero
  natCast_succ n := by ext; exact Nat.cast_succ n
  intCast z := ⟨z⟩
  intCast_ofNat n := by ext; exact Int.cast_natCast n
  intCast_negSucc n := by ext; exact Int.cast_negSucc n
  mul_comm x y := by ext; exact mul_comm x.val y.val

@[simp] theorem val_zero {p N : ℕ} : (0 : TruncSpace p N).val = 0 := rfl
@[simp] theorem val_one {p N : ℕ} : (1 : TruncSpace p N).val = 1 := rfl
@[simp] theorem val_add {p N : ℕ} (x y : TruncSpace p N) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg {p N : ℕ} (x : TruncSpace p N) : (-x).val = -x.val := rfl
@[simp] theorem val_sub {p N : ℕ} (x y : TruncSpace p N) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_mul {p N : ℕ} (x y : TruncSpace p N) : (x * y).val = x.val * y.val := rfl
@[simp] theorem val_pow {p N : ℕ} (x : TruncSpace p N) (k : ℕ) : (x ^ k).val = x.val ^ k := rfl
@[simp] theorem val_natCast {p N : ℕ} (n : ℕ) : (n : TruncSpace p N).val = (n : ZMod (p ^ N)) :=
  rfl
@[simp] theorem val_intCast {p N : ℕ} (z : ℤ) : (z : TruncSpace p N).val = (z : ZMod (p ^ N)) :=
  rfl
@[simp] theorem val_nsmul {p N : ℕ} (n : ℕ) (x : TruncSpace p N) : (n • x).val = n • x.val := rfl
@[simp] theorem val_zsmul {p N : ℕ} (z : ℤ) (x : TruncSpace p N) : (z • x).val = z • x.val := rfl

/-- Canonical ring isomorphism between `TruncSpace p N` and `ZMod (p ^ N)`. -/
def valRingEquiv (p N : ℕ) : TruncSpace p N ≃+* ZMod (p ^ N) where
  toEquiv := valEquiv p N
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem valRingEquiv_apply {p N : ℕ} (x : TruncSpace p N) : valRingEquiv p N x = x.val := rfl

@[simp, grind =]
theorem valRingEquiv_symm_apply {p N : ℕ} (z : ZMod (p ^ N)) :
    (valRingEquiv p N).symm z = ⟨z⟩ := rfl

@[simp]
theorem val_sum {p N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TruncSpace p N) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (valRingEquiv p N) f s

/-- Fintype instance on `TruncSpace p N` via `ZMod (p ^ N)` when $p^N \ne 0$. -/
instance instFintype (p N : ℕ) [NeZero (p ^ N)] : Fintype (TruncSpace p N) :=
  Fintype.ofEquiv (ZMod (p ^ N)) (valEquiv p N).symm

/-- `TruncSpace p N` has cardinality $p^N$ whenever $p^N \ne 0$. -/
@[simp]
theorem card_truncSpace (p N : ℕ) [NeZero (p ^ N)] :
    Fintype.card (TruncSpace p N) = p ^ N := by
  rw [Fintype.card_congr (valEquiv p N), ZMod.card]

/-- `Nat.card (TruncSpace p N)` equals $p^N$. -/
theorem natCard_truncSpace (p N : ℕ) :
    Nat.card (TruncSpace p N) = p ^ N := by
  rw [Nat.card_congr (valEquiv p N), Nat.card_zmod]

/-- Level-$0$ truncated space `TruncSpace p 0` is a singleton (`Unique`). -/
instance instUniqueZero (p : ℕ) : Unique (TruncSpace p 0) where
  default := 0
  uniq x := TruncSpace.ext <| by
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim x.val 0

/-- Discrete measurable space on `TruncSpace p N`, matching `ZMod.instMeasurableSpace`. -/
instance instMeasurableSpace (p N : ℕ) : MeasurableSpace (TruncSpace p N) := ⊤

end TruncSpace

end TruncSpaceCarrier

section QuotientUltrametric

section TruncDistDefs

variable {p N : ℕ}

/-- The canonical quotient ultrametric $d_N(x, y)$ on $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$,
defined by $d_N(x, x) = 0$ and $d_N(x, y) = p^{-v_p((x - y).\mathrm{val})}$ for $x \ne y$. -/
noncomputable def truncDist (x y : TruncSpace p N) : ℝ :=
  if x = y then 0 else (p : ℝ) ^ (-(padicValNat p (x.val - y.val).val : ℤ))

/-- Equational unfolding of `PadicLearning.truncDist`. -/
theorem truncDist_def (x y : TruncSpace p N) :
    truncDist x y =
      if x = y then 0 else (p : ℝ) ^ (-(padicValNat p (x.val - y.val).val : ℤ)) := rfl

/-- The quotient distance of any point to itself is $0$. -/
@[simp, grind =]
theorem truncDist_self (x : TruncSpace p N) : truncDist x x = 0 := by
  simp [truncDist_def]

/-- Evaluation of `truncDist` on distinct points. -/
theorem truncDist_of_ne {x y : TruncSpace p N} (hxy : x ≠ y) :
    truncDist x y = (p : ℝ) ^ (-(padicValNat p (x.val - y.val).val : ℤ)) := by
  simp [truncDist_def, hxy]

/-- The quotient distance `truncDist` is everywhere nonnegative. -/
theorem truncDist_nonneg (x y : TruncSpace p N) : 0 ≤ truncDist x y := by
  rw [truncDist_def]
  split_ifs
  · exact le_rfl
  · positivity

end TruncDistDefs

variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

/-- Two points in `TruncSpace p N` have zero quotient distance if and only if they are equal. -/
@[simp, grind =]
theorem truncDist_eq_zero_iff {x y : TruncSpace p N} : truncDist x y = 0 ↔ x = y := by
  rw [truncDist_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    exact iff_of_false (zpow_ne_zero _ hp0.ne') h

private lemma padicValNat_val_lt_of_ne_zero {u : ZMod (p ^ N)} (hu : u ≠ 0) :
    padicValNat p u.val < N := by
  have hu_pos : 0 < u.val := ZMod.val_pos.mpr hu
  have hu_lt : u.val < p ^ N := ZMod.val_lt u
  by_contra hge
  push Not at hge
  have hdvd : p ^ N ∣ u.val :=
    (pow_dvd_pow p hge).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p u.val)
  exact (Nat.le_of_dvd hu_pos hdvd).not_gt hu_lt

private lemma padicValNat_neg_val {u : ZMod (p ^ N)} (hu : u ≠ 0) :
    padicValNat p (-u).val = padicValNat p u.val := by
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  have hu_pos : 0 < u.val := ZMod.val_pos.mpr hu
  have hu_lt : u.val < p ^ N := ZMod.val_lt u
  have hneg_val : (-u).val = p ^ N - u.val := by rw [ZMod.neg_val, ite_eq_right hu]
  set k := padicValNat p u.val
  have hk_def : k = multiplicity p u.val := Nat.padicValNat_def
  have hk_lt : k < N := padicValNat_val_lt_of_ne_zero hu
  have hk_dvd_u : p ^ k ∣ u.val := hk_def ▸ pow_multiplicity_dvd p u.val
  have hk1_ndvd_u : ¬ p ^ (k + 1) ∣ u.val := hk_def ▸ pow_succ_multiplicity_not_dvd hu_pos.ne'
  have hk_dvd_pN : p ^ k ∣ p ^ N := pow_dvd_pow p hk_lt.le
  have hk1_dvd_pN : p ^ (k + 1) ∣ p ^ N := pow_dvd_pow p hk_lt
  have hk_dvd_neg : p ^ k ∣ (-u).val := by
    rw [hneg_val]
    exact Nat.dvd_sub hk_dvd_pN hk_dvd_u
  have hk1_ndvd_neg : ¬ p ^ (k + 1) ∣ (-u).val := by
    intro h
    rw [hneg_val] at h
    have hu_eq : u.val = p ^ N - (p ^ N - u.val) := by omega
    exact hk1_ndvd_u (hu_eq ▸ Nat.dvd_sub hk1_dvd_pN h)
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_of_dvd_of_not_dvd hk_dvd_neg hk1_ndvd_neg

/-- The quotient distance `truncDist` is symmetric. -/
theorem truncDist_symm (x y : TruncSpace p N) : truncDist x y = truncDist y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have hyx : y ≠ x := Ne.symm hxy
  rw [truncDist_of_ne hxy, truncDist_of_ne hyx]
  have hu : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (TruncSpace.ext h))
  rw [show y.val - x.val = -(x.val - y.val) by ring, padicValNat_neg_val hu]

private lemma truncDist_toZModPow_eq_ite (x y : ℤ_[p]) :
    truncDist (⟨PadicInt.toZModPow N x⟩ : TruncSpace p N) ⟨PadicInt.toZModPow N y⟩ =
      if PadicInt.toZModPow N x = PadicInt.toZModPow N y then 0 else dist x y := by
  by_cases hxy : PadicInt.toZModPow N x = PadicInt.toZModPow N y
  · have hmk : (⟨PadicInt.toZModPow N x⟩ : TruncSpace p N) = ⟨PadicInt.toZModPow N y⟩ :=
      TruncSpace.ext hxy
    simp [hxy]
  have hmk : (⟨PadicInt.toZModPow N x⟩ : TruncSpace p N) ≠ ⟨PadicInt.toZModPow N y⟩ :=
    fun h ↦ hxy (congrArg TruncSpace.val h)
  rw [ite_eq_right hxy, truncDist_of_ne hmk]
  set z : ℤ_[p] := x - y
  have hz_mod : PadicInt.toZModPow N z ≠ 0 := by
    rw [map_sub, sub_ne_zero]
    exact hxy
  have hz_ndvd : ¬ (p : ℤ_[p]) ^ N ∣ z := (PadicInt.toZModPow_eq_zero_iff_dvd N z).not.mp hz_mod
  have hz_norm_gt : (p : ℝ) ^ (-(N : ℤ)) < ‖z‖ := by
    rw [← not_le, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact hz_ndvd
  have happr_lt : ‖-(z - (z.appr N : ℤ_[p]))‖ < ‖z‖ := by
    rw [norm_neg]
    exact (PadicInt.norm_sub_appr_le z N).trans_lt hz_norm_gt
  have happr_norm : ‖(z.appr N : ℤ_[p])‖ = ‖z‖ := by
    have hsum : (z.appr N : ℤ_[p]) = -(z - (z.appr N : ℤ_[p])) + z := by ring
    rw [hsum, PadicInt.norm_add_eq_max_of_ne happr_lt.ne, max_eq_right happr_lt.le]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have happr_ne : z.appr N ≠ 0 := by
    intro h0
    have hz0 : ‖z‖ = 0 := by simpa [h0] using happr_norm.symm
    have hpow0 : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) := by positivity
    linarith [hpow0, hz_norm_gt]
  have happr_cast_ne : (z.appr N : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr happr_ne
  rw [dist_eq_norm, show x - y = z from rfl, ← happr_norm,
    PadicInt.norm_eq_zpow_neg_valuation happr_cast_ne, PadicInt.valuation_natCast]
  have hval : ((⟨PadicInt.toZModPow N x⟩ : TruncSpace p N).val -
      (⟨PadicInt.toZModPow N y⟩ : TruncSpace p N).val).val = z.appr N := by
    dsimp only
    rw [← map_sub, PadicInt.val_toZModPow_eq_appr]
  rw [hval]

/-- The quotient distance `truncDist` satisfies the strong (ultrametric) triangle inequality. -/
theorem truncDist_triangle_max (x y z : TruncSpace p N) :
    truncDist x z ≤ max (truncDist x y) (truncDist y z) := by
  by_cases hxz : x = z
  · subst hxz
    rw [truncDist_self]
    exact le_max_of_le_left (truncDist_nonneg _ _)
  by_cases hxy : x = y
  · subst hxy
    exact le_max_right _ _
  by_cases hyz : y = z
  · subst hyz
    exact le_max_left _ _
  obtain ⟨x', hx'⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N) x.val
  obtain ⟨y', hy'⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N) y.val
  obtain ⟨z', hz'⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N) z.val
  have hx_eq : x = ⟨PadicInt.toZModPow N x'⟩ := TruncSpace.ext hx'.symm
  have hy_eq : y = ⟨PadicInt.toZModPow N y'⟩ := TruncSpace.ext hy'.symm
  have hz_eq : z = ⟨PadicInt.toZModPow N z'⟩ := TruncSpace.ext hz'.symm
  have hne_xz : PadicInt.toZModPow N x' ≠ PadicInt.toZModPow N z' := by
    rw [hx', hz']
    exact fun h ↦ hxz (TruncSpace.ext h)
  have hne_xy : PadicInt.toZModPow N x' ≠ PadicInt.toZModPow N y' := by
    rw [hx', hy']
    exact fun h ↦ hxy (TruncSpace.ext h)
  have hne_yz : PadicInt.toZModPow N y' ≠ PadicInt.toZModPow N z' := by
    rw [hy', hz']
    exact fun h ↦ hyz (TruncSpace.ext h)
  rw [hx_eq, hy_eq, hz_eq, truncDist_toZModPow_eq_ite, truncDist_toZModPow_eq_ite,
    truncDist_toZModPow_eq_ite, ite_eq_right hne_xz, ite_eq_right hne_xy, ite_eq_right hne_yz]
  exact dist_triangle_max x' y' z'

/-- Canonical metric space on `TruncSpace p N` induced by the quotient ultrametric `truncDist`.
Its induced topology is discrete (`TruncSpace.instDiscreteTopology`). -/
noncomputable instance TruncSpace.instMetricSpace : MetricSpace (TruncSpace p N) where
  dist := truncDist
  dist_self := truncDist_self
  dist_comm := truncDist_symm
  dist_triangle x y z :=
    (truncDist_triangle_max x y z).trans
      (max_le (le_add_of_nonneg_right (truncDist_nonneg y z))
        (le_add_of_nonneg_left (truncDist_nonneg x y)))
  eq_of_dist_eq_zero := (truncDist_eq_zero_iff).mp

/-- Definitional formula for `dist` on `TruncSpace p N`. -/
theorem TruncSpace.dist_def (x y : TruncSpace p N) : dist x y = truncDist x y := rfl

/-- `TruncSpace p N` satisfies the strong triangle inequality (`IsUltrametricDist`). -/
instance TruncSpace.instIsUltrametricDist : IsUltrametricDist (TruncSpace p N) :=
  ⟨truncDist_triangle_max⟩

/-- Distinct points in `TruncSpace p N` are separated by strictly more than $p^{-N}$. -/
theorem pow_neg_lt_dist_of_ne {x y : TruncSpace p N} (hxy : x ≠ y) :
    (p : ℝ) ^ (-(N : ℤ)) < dist x y := by
  rw [TruncSpace.dist_def, truncDist_of_ne hxy]
  have hu : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (TruncSpace.ext h))
  have hlt : padicValNat p (x.val - y.val).val < N := padicValNat_val_lt_of_ne_zero hu
  refine zpow_lt_zpow_right₀ (by exact_mod_cast hp.out.one_lt) ?_
  exact neg_lt_neg (by exact_mod_cast hlt)

/-- Every distance in `TruncSpace p N` is at most $1$. -/
theorem TruncSpace.dist_le_one (x y : TruncSpace p N) : dist x y ≤ 1 := by
  rw [TruncSpace.dist_def, truncDist_def]
  split_ifs
  · exact zero_le_one
  · exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by simp)

/-- The quotient ultrametric topology on `TruncSpace p N` is discrete, since every open ball of
radius $p^{-N}$ is a singleton. -/
instance TruncSpace.instDiscreteTopology : DiscreteTopology (TruncSpace p N) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(N : ℤ)) := by positivity
  have hball : Metric.ball x ((p : ℝ) ^ (-(N : ℤ))) = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hyx
      exact not_le_of_gt h (pow_neg_lt_dist_of_ne hyx).le
    · rintro rfl
      simpa using hr
  rw [← hball]
  exact Metric.isOpen_ball

/-- `TruncSpace p N` is complete, being finite and compact. -/
instance TruncSpace.instCompleteSpace : CompleteSpace (TruncSpace p N) :=
  ⟨fun hf ↦ by simpa using isCompact_univ.isComplete _ hf⟩

/-- The discrete measurable space on `TruncSpace p N` coincides with its Borel $\sigma$-algebra
for the quotient ultrametric topology. -/
instance TruncSpace.instBorelSpace : BorelSpace (TruncSpace p N) :=
  ⟨borel_eq_top_of_discrete.symm⟩

end QuotientUltrametric

section TruncProj

variable (p : ℕ) [hp : Fact p.Prime]

/-- The canonical truncation map $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$
induced by `PadicInt.toZModPow N`. -/
noncomputable def truncProj (N : ℕ) (x : ℤ_[p]) : TruncSpace p N :=
  ⟨PadicInt.toZModPow N x⟩

/-- Definitional unfolding of `PadicLearning.truncProj`. -/
theorem truncProj_def (N : ℕ) (x : ℤ_[p]) :
    truncProj p N x = ⟨PadicInt.toZModPow N x⟩ := rfl

/-- The underlying `ZMod (p ^ N)` value of `truncProj p N x` is `PadicInt.toZModPow N x`. -/
@[simp, grind =]
theorem val_truncProj (N : ℕ) (x : ℤ_[p]) :
    (truncProj p N x).val = PadicInt.toZModPow N x := rfl

/-- `PadicLearning.truncProj p N` bundled as a ring homomorphism
$\mathbb{Z}_p \to+* \mathbb{X}_N$. -/
noncomputable def truncProjRingHom (N : ℕ) : ℤ_[p] →+* TruncSpace p N where
  toFun := truncProj p N
  map_one' := TruncSpace.ext (map_one (PadicInt.toZModPow N))
  map_mul' x y := TruncSpace.ext (map_mul (PadicInt.toZModPow N) x y)
  map_zero' := TruncSpace.ext (map_zero (PadicInt.toZModPow N))
  map_add' x y := TruncSpace.ext (map_add (PadicInt.toZModPow N) x y)

@[simp, grind =]
theorem truncProjRingHom_apply (N : ℕ) (x : ℤ_[p]) :
    truncProjRingHom p N x = truncProj p N x := rfl

variable {p}

@[simp]
theorem truncProj_zero (N : ℕ) : truncProj p N 0 = 0 := (truncProjRingHom p N).map_zero

@[simp]
theorem truncProj_one (N : ℕ) : truncProj p N 1 = 1 := (truncProjRingHom p N).map_one

@[simp]
theorem truncProj_add (N : ℕ) (x y : ℤ_[p]) :
    truncProj p N (x + y) = truncProj p N x + truncProj p N y :=
  (truncProjRingHom p N).map_add x y

@[simp]
theorem truncProj_neg (N : ℕ) (x : ℤ_[p]) : truncProj p N (-x) = -truncProj p N x :=
  (truncProjRingHom p N).map_neg x

@[simp]
theorem truncProj_sub (N : ℕ) (x y : ℤ_[p]) :
    truncProj p N (x - y) = truncProj p N x - truncProj p N y :=
  (truncProjRingHom p N).map_sub x y

@[simp]
theorem truncProj_mul (N : ℕ) (x y : ℤ_[p]) :
    truncProj p N (x * y) = truncProj p N x * truncProj p N y :=
  (truncProjRingHom p N).map_mul x y

@[simp]
theorem truncProj_pow (N : ℕ) (x : ℤ_[p]) (k : ℕ) :
    truncProj p N (x ^ k) = truncProj p N x ^ k :=
  (truncProjRingHom p N).map_pow x k

@[simp]
theorem truncProj_natCast (N n : ℕ) : truncProj p N (n : ℤ_[p]) = (n : TruncSpace p N) :=
  map_natCast (truncProjRingHom p N) n

@[simp]
theorem truncProj_intCast (N : ℕ) (z : ℤ) : truncProj p N (z : ℤ_[p]) = (z : TruncSpace p N) :=
  map_intCast (truncProjRingHom p N) z

/-- Base-$p$ partial-sum formula for the truncation map:
$\pi_N(x) = \sum_{j=0}^{N-1} d_j(x)\, p^j$ in $\mathbb{Z}/p^N\mathbb{Z}$. -/
theorem truncProj_eq_sum_digits (N : ℕ) (x : ℤ_[p]) :
    (truncProj p N x).val =
      ∑ j ∈ Finset.range N, (x.digit j : ZMod (p ^ N)) * (p : ZMod (p ^ N)) ^ j := by
  rw [val_truncProj, PadicInt.toZModPow_eq_natCast_appr, PadicInt.appr_eq_sum_digit_mul_pow]
  push_cast
  rfl

/-- Base-$p$ partial-sum formula inside `TruncSpace p N`. -/
theorem truncProj_eq_sum_digits_truncSpace (N : ℕ) (x : ℤ_[p]) :
    truncProj p N x =
      ∑ j ∈ Finset.range N,
        (x.digit j : TruncSpace p N) * (p : TruncSpace p N) ^ j := by
  ext
  rw [truncProj_eq_sum_digits, TruncSpace.val_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

variable (p) in
/-- The truncation projection $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$ is surjective. -/
theorem truncProj_surjective (N : ℕ) : Function.Surjective (truncProj p N) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) N) y.val
  exact ⟨x, TruncSpace.ext hx⟩

/-- The truncation projection $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$ is continuous. -/
@[continuity, fun_prop]
theorem truncProj_continuous (N : ℕ) : Continuous (truncProj (p := p) N) :=
  continuous_of_discreteTopology.comp (PadicInt.continuous_toZModPow N)

/-- The truncation projection $\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$ is Borel measurable with
respect to any measurable space on $\mathbb{Z}_p$ making open sets measurable. -/
@[fun_prop]
theorem truncProj_measurable [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] (N : ℕ) :
    Measurable (truncProj (p := p) N) :=
  (truncProj_continuous N).measurable

/-- Two $p$-adic integers have the same level-$N$ truncation if and only if their $p$-adic distance
is at most $p^{-N}$. -/
theorem truncProj_eq_iff_dist_le (N : ℕ) {x y : ℤ_[p]} :
    truncProj p N x = truncProj p N y ↔ dist x y ≤ (p : ℝ) ^ (-(N : ℤ)) := by
  rw [TruncSpace.ext_iff, val_truncProj, val_truncProj, PadicInt.toZModPow_eq_iff_dvd_sub,
    ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, dist_eq_norm,
    norm_sub_rev]

/-- Quotient distance formula along $\pi_N$: $d_N(\pi_N(x), \pi_N(y))$ equals $0$ when
$\pi_N(x) = \pi_N(y)$ and equals $d_p(x, y)$ otherwise. -/
theorem dist_truncProj_eq_ite (N : ℕ) (x y : ℤ_[p]) :
    dist (truncProj p N x) (truncProj p N y) =
      if truncProj p N x = truncProj p N y then 0 else dist x y := by
  rw [TruncSpace.dist_def, truncProj_def, truncProj_def, truncDist_toZModPow_eq_ite]
  simp only [TruncSpace.ext_iff]

/-- The truncation projection $\pi_N$ preserves distances between points with distinct
truncations. -/
theorem dist_truncProj_eq_of_ne {N : ℕ} {x y : ℤ_[p]} (h : truncProj p N x ≠ truncProj p N y) :
    dist (truncProj p N x) (truncProj p N y) = dist x y := by
  rw [dist_truncProj_eq_ite, ite_eq_right h]

/-- The truncation projection $\pi_N$ is distance-nonincreasing ($1$-Lipschitz). -/
theorem dist_truncProj_le (N : ℕ) (x y : ℤ_[p]) :
    dist (truncProj p N x) (truncProj p N y) ≤ dist x y := by
  rw [dist_truncProj_eq_ite]
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

/-- The truncation projection $\pi_N$ is $1$-Lipschitz. -/
theorem lipschitzWith_truncProj (N : ℕ) : LipschitzWith 1 (truncProj (p := p) N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using dist_truncProj_le N x y

end TruncProj

section TruncBalls

variable (p : ℕ) [hp : Fact p.Prime]

/-- The closed ultrametric ball of depth $k$ centered at $a \in \mathbb{X}_N$, i.e.,
$\{z \in \mathbb{X}_N : d_N(z, a) \le p^{-k}\}$. -/
noncomputable def truncBall (N k : ℕ) (a : TruncSpace p N) : Set (TruncSpace p N) :=
  Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ)))

/-- Definitional unfolding of `PadicLearning.truncBall`. -/
theorem truncBall_def {N : ℕ} (k : ℕ) (a : TruncSpace p N) :
    truncBall p N k a = Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ))) := rfl

variable {p}

@[simp, grind =]
theorem mem_truncBall_iff {N k : ℕ} {a z : TruncSpace p N} :
    z ∈ truncBall p N k a ↔ dist z a ≤ (p : ℝ) ^ (-(k : ℤ)) := Iff.rfl

/-- Every center belongs to its own ball in `TruncSpace p N`. -/
theorem self_mem_truncBall {N : ℕ} (k : ℕ) (a : TruncSpace p N) : a ∈ truncBall p N k a := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [mem_truncBall_iff, dist_self]
  positivity

/-- Every ball in `TruncSpace p N` is nonempty. -/
theorem truncBall_nonempty {N : ℕ} (k : ℕ) (a : TruncSpace p N) : (truncBall p N k a).Nonempty :=
  ⟨a, self_mem_truncBall k a⟩

/-- Every point of a ball in `TruncSpace p N` is also a center of that ball. -/
theorem truncBall_eq_of_mem {N k : ℕ} {a b : TruncSpace p N} (hb : b ∈ truncBall p N k a) :
    truncBall p N k a = truncBall p N k b :=
  IsUltrametricDist.closedBall_eq_of_mem hb

private lemma pow_dvd_int_of_zmod_eq_pow_mul {p N k : ℕ} [NeZero (p ^ N)] (hk : k ≤ N) {a : ℤ}
    {w : ZMod (p ^ N)} (h : (a : ZMod (p ^ N)) = (p : ZMod (p ^ N)) ^ k * w) :
    ((p ^ k : ℕ) : ℤ) ∣ a := by
  have hmod : a ≡ ((p ^ k : ℕ) : ℤ) * w.val [ZMOD (p ^ N : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h
  have hd : ((p ^ k : ℕ) : ℤ) ∣ a - ((p ^ k : ℕ) : ℤ) * w.val :=
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hk)).trans (Int.modEq_iff_dvd.mp hmod.symm)
  simpa using dvd_add hd (dvd_mul_right ((p ^ k : ℕ) : ℤ) w.val)

/-- Every ball of depth $k$ in `TruncSpace p N` equals the coset
$a + p^k (\mathbb{Z}/p^N\mathbb{Z})$ as a congruence class in $\mathbb{Z}/p^N\mathbb{Z}$. -/
theorem truncBall_eq_coset {N : ℕ} (k : ℕ) (a : TruncSpace p N) :
    truncBall p N k a =
      {z : TruncSpace p N |
        ∃ u : TruncSpace p N, z.val = a.val + (p : ZMod (p ^ N)) ^ k * u.val} := by
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  ext z
  simp only [mem_truncBall_iff, Set.mem_ofPred_eq]
  rcases le_or_gt k N with hk | hk
  · refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hza : z = a
      · refine ⟨0, by simp [hza]⟩
      rw [TruncSpace.dist_def, truncDist_of_ne hza] at h
      have hle_val : k ≤ padicValNat p (z.val - a.val).val := by
        have hzpow :=
          (zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)).mp h
        exact_mod_cast neg_le_neg_iff.mp hzpow
      obtain ⟨q, hq⟩ : p ^ k ∣ (z.val - a.val).val :=
        (pow_dvd_pow p hle_val).trans
          (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p _)
      refine ⟨⟨(q : ZMod (p ^ N))⟩, ?_⟩
      have hcast : z.val - a.val = (p : ZMod (p ^ N)) ^ k * (q : ZMod (p ^ N)) := by
        rw [← ZMod.natCast_zmod_val (z.val - a.val), hq]; push_cast; rfl
      calc z.val = a.val + (z.val - a.val) := (add_sub_cancel a.val z.val).symm
        _ = a.val + (p : ZMod (p ^ N)) ^ k * (⟨(q : ZMod (p ^ N))⟩ : TruncSpace p N).val := by
          rw [hcast]
    · rintro ⟨u, hu⟩
      by_cases hza : z = a
      · rw [hza, dist_self]; positivity
      rw [TruncSpace.dist_def, truncDist_of_ne hza]
      have hzu : z.val - a.val = (p : ZMod (p ^ N)) ^ k * u.val := sub_eq_iff_eq_add'.mpr hu
      have hm_ne : (z.val - a.val).val ≠ 0 := fun h0 ↦
        hza (TruncSpace.ext (sub_eq_zero.mp (by
          rw [← ZMod.natCast_zmod_val (z.val - a.val), h0, Nat.cast_zero])))
      have hdvd_m : p ^ k ∣ (z.val - a.val).val :=
        Int.natCast_dvd_natCast.mp (pow_dvd_int_of_zmod_eq_pow_mul hk (by
          rw [Int.cast_natCast, ZMod.natCast_zmod_val, hzu]))
      have hle_val : k ≤ padicValNat p (z.val - a.val).val := by
        rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hm_ne]
        exact hdvd_m
      exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le)
        (neg_le_neg (by exact_mod_cast hle_val))
  · have hpN_pow : (p : ZMod (p ^ N)) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p hk.le
    refine ⟨fun h ↦ ⟨0, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hza : z = a := by
        by_contra hne
        have h1 := pow_neg_lt_dist_of_ne hne
        have h2 : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-(N : ℤ)) :=
          zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
        linarith
      simp [hza, hpN_pow]
    · rw [hpN_pow, zero_mul, add_zero] at hu
      rw [TruncSpace.ext hu, dist_self]; positivity

/-- For $k \le N$, the preimage under $\pi_N$ of a depth-$k$ ball in $\mathbb{X}_N$ is the
corresponding depth-$k$ closed ball in $\mathbb{Z}_p$. -/
theorem truncProj_preimage_truncBall {N k : ℕ} (hk : k ≤ N) (a : ℤ_[p]) :
    truncProj p N ⁻¹' truncBall p N k (truncProj p N a) =
      Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  ext x
  simp only [Set.mem_preimage, mem_truncBall_iff, Metric.mem_closedBall]
  rw [dist_truncProj_eq_ite]
  split_ifs with h
  · have hleN : dist x a ≤ (p : ℝ) ^ (-(N : ℤ)) := (truncProj_eq_iff_dist_le N).mp h
    have hNk : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(k : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
    exact iff_of_true (by positivity) (hleN.trans hNk)
  · rfl

/-- The image under $\pi_N$ of any depth-$k$ closed ball in $\mathbb{Z}_p$ is the depth-$k$ ball
in $\mathbb{X}_N$ centered at $\pi_N(a)$. -/
theorem truncProj_image_closedBall (N k : ℕ) (a : ℤ_[p]) :
    truncProj p N '' Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ))) =
      truncBall p N k (truncProj p N a) := by
  rcases le_or_gt k N with hk | hk
  · rw [← truncProj_preimage_truncBall hk a]
    exact Set.image_preimage_eq _ (truncProj_surjective p N)
  · have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, mem_truncBall_iff]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ (dist_truncProj_le N x a).trans hx,
      fun hz ↦ ⟨a, by simp only [dist_self]; positivity, ?_⟩⟩
    by_contra hne
    have h1 := pow_neg_lt_dist_of_ne (Ne.symm hne)
    have h2 : (p : ℝ) ^ (-(k : ℤ)) ≤ (p : ℝ) ^ (-(N : ℤ)) :=
      zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)
    linarith

/-- Every depth-$N$ ball in $\mathbb{X}_N$ is the singleton of its center. -/
theorem truncBall_eq_singleton_self {N : ℕ} (a : TruncSpace p N) :
    truncBall p N N a = {a} := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  ext z
  simp only [mem_truncBall_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ by_contra fun hne ↦ (pow_neg_lt_dist_of_ne hne).not_ge h, ?_⟩
  rintro rfl
  rw [dist_self]; positivity

/-- The depth-$0$ ball in $\mathbb{X}_N$ is the entire space $\mathbb{X}_N$. -/
theorem truncBall_zero_eq_univ {N : ℕ} (a : TruncSpace p N) :
    truncBall p N 0 a = Set.univ := by
  ext z
  simp only [mem_truncBall_iff, CharP.cast_eq_zero, neg_zero, zpow_zero, Set.mem_univ, iff_true]
  exact TruncSpace.dist_le_one z a

/-- For $k \le N$, every depth-$k$ ball in `TruncSpace p N` has cardinality $p^{N - k}$. -/
theorem card_truncBall {N k : ℕ} (hk : k ≤ N) (a : TruncSpace p N) :
    (truncBall p N k a).ncard = p ^ (N - k) := by
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  have : NeZero (p ^ (N - k)) := ⟨(pow_pos hp.out.pos (N - k)).ne'⟩
  let f : ZMod (p ^ (N - k)) → TruncSpace p N :=
    fun r ↦ ⟨a.val + (p : ZMod (p ^ N)) ^ k * (r.val : ZMod (p ^ N))⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hr
    have hval : (p : ZMod (p ^ N)) ^ k * (r₁.val : ZMod (p ^ N)) =
        (p : ZMod (p ^ N)) ^ k * (r₂.val : ZMod (p ^ N)) :=
      add_left_cancel (congrArg TruncSpace.val hr)
    have hmod : p ^ k * r₁.val ≡ p ^ k * r₂.val [MOD p ^ N] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact hval
    have hsub_dvd : (p ^ N : ℤ) ∣ (p ^ k : ℤ) * ((r₁.val : ℤ) - r₂.val) := by
      simpa [mul_sub] using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    have hp_eq : (p ^ N : ℤ) = (p ^ k : ℤ) * p ^ (N - k) := by
      exact_mod_cast (show p ^ N = p ^ k * p ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hk])
    have hpk_pos : (0 : ℤ) < p ^ k := by
      have : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
      positivity
    have hd_red : (p ^ (N - k) : ℤ) ∣ (r₁.val : ℤ) - r₂.val :=
      (mul_dvd_mul_iff_left hpk_pos.ne').mp (hp_eq ▸ hsub_dvd)
    have hmod_red : r₁.val ≡ r₂.val [MOD p ^ (N - k)] :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd_red).symm
    change r₁.val % p ^ (N - k) = r₂.val % p ^ (N - k) at hmod_red
    rw [Nat.mod_eq_of_lt (ZMod.val_lt r₁), Nat.mod_eq_of_lt (ZMod.val_lt r₂)] at hmod_red
    exact ZMod.val_injective _ hmod_red
  have hrange : truncBall p N k a = Set.range f := by
    rw [truncBall_eq_coset]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, f]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ⟨⟨(r.val : ZMod (p ^ N))⟩,
      (congrArg TruncSpace.val hr).symm⟩⟩
    refine ⟨(u.val.val : ZMod (p ^ (N - k))), TruncSpace.ext ?_⟩
    have hdiv : u.val.val =
        u.val.val % p ^ (N - k) + p ^ (N - k) * (u.val.val / p ^ (N - k)) :=
      (Nat.mod_add_div u.val.val (p ^ (N - k))).symm
    have hpow_zero : (p : ZMod (p ^ N)) ^ k * (p : ZMod (p ^ N)) ^ (N - k) = 0 := by
      rw [← pow_add, Nat.add_sub_of_le hk, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    have hu_eq : (p : ZMod (p ^ N)) ^ k * u.val =
        (p : ZMod (p ^ N)) ^ k * ((u.val.val : ZMod (p ^ (N - k))).val : ZMod (p ^ N)) := by
      calc (p : ZMod (p ^ N)) ^ k * u.val
          = (p : ZMod (p ^ N)) ^ k * (u.val.val : ZMod (p ^ N)) := by
            rw [ZMod.natCast_zmod_val]
        _ = (p : ZMod (p ^ N)) ^ k *
              ((u.val.val % p ^ (N - k) : ℕ) +
                p ^ (N - k) * (u.val.val / p ^ (N - k)) : ℕ) := by rw [← hdiv]
        _ = (p : ZMod (p ^ N)) ^ k * (u.val.val % p ^ (N - k) : ZMod (p ^ N)) +
              ((p : ZMod (p ^ N)) ^ k * (p : ZMod (p ^ N)) ^ (N - k)) *
                (u.val.val / p ^ (N - k) : ZMod (p ^ N)) := by push_cast; ring
        _ = (p : ZMod (p ^ N)) ^ k * ((u.val.val : ZMod (p ^ (N - k))).val : ZMod (p ^ N)) := by
            rw [hpow_zero, zero_mul, add_zero, ZMod.val_natCast]
    rw [← hu_eq, ← hu]
  rw [hrange, Set.ncard_range_of_injective hf_inj, Nat.card_zmod]

/-- Equal balls of depths at most $N$ in `TruncSpace p N` have equal depths. -/
theorem truncBall_depth_unique {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N)
    {a b : TruncSpace p N} (h : truncBall p N k₁ a = truncBall p N k₂ b) : k₁ = k₂ := by
  have hcard := congrArg Set.ncard h
  rw [card_truncBall hk₁, card_truncBall hk₂] at hcard
  have hsub := Nat.pow_right_injective hp.out.two_le hcard
  omega

/-- For $k_1, k_2 \le N$, `truncBall p N k₁ a ⊆ truncBall p N k₂ b` holds if and only if
$k_2 \le k_1$ and $a \in \mathrm{truncBall}\;p\;N\;k_2\;b$. -/
theorem truncBall_subset_iff {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N)
    {a b : TruncSpace p N} :
    truncBall p N k₁ a ⊆ truncBall p N k₂ b ↔ k₂ ≤ k₁ ∧ a ∈ truncBall p N k₂ b := by
  refine ⟨fun hsub ↦ ⟨?_, hsub (self_mem_truncBall k₁ a)⟩, fun ⟨hle, ha⟩ ↦ ?_⟩
  · have hcard : (truncBall p N k₁ a).ncard ≤ (truncBall p N k₂ b).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [card_truncBall hk₁, card_truncBall hk₂] at hcard
    have hpow := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard
    omega
  · rw [truncBall_eq_of_mem ha]
    exact Metric.closedBall_subset_closedBall
      (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega))

/-- Any two balls in `TruncSpace p N` are either nested or disjoint. -/
theorem truncBall_subset_trichotomy {N : ℕ} (k₁ k₂ : ℕ) (a b : TruncSpace p N) :
    truncBall p N k₁ a ⊆ truncBall p N k₂ b ∨
      truncBall p N k₂ b ⊆ truncBall p N k₁ a ∨
      Disjoint (truncBall p N k₁ a) (truncBall p N k₂ b) :=
  IsUltrametricDist.closedBall_subset_trichotomy _ _ _ _

/-- Any two balls of the same depth in `TruncSpace p N` are either equal or disjoint. -/
theorem truncBall_eq_or_disjoint {N : ℕ} (k : ℕ) (a b : TruncSpace p N) :
    truncBall p N k a = truncBall p N k b ∨ Disjoint (truncBall p N k a) (truncBall p N k b) :=
  IsUltrametricDist.closedBall_eq_or_disjoint _ _ _

/-- A depth-$k$ ball in `TruncSpace p N` decomposes as the union of its $p$ child balls at depth
$k + 1$. -/
theorem truncBall_eq_biUnion_children {N : ℕ} (k : ℕ) (a : TruncSpace p N) :
    truncBall p N k a =
      ⋃ j ∈ Finset.range p,
        truncBall p N (k + 1) ⟨a.val + (p : ZMod (p ^ N)) ^ k * (j : ZMod (p ^ N))⟩ := by
  rw [truncBall_eq_coset]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, truncBall_eq_coset]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨j, _, v, hv⟩ ↦ ?_⟩
  · set r := u.val.val % p
    set q := u.val.val / p
    refine ⟨r, Nat.mod_lt _ hp.out.pos, ⟨(q : ZMod (p ^ N))⟩, ?_⟩
    have hcast : u.val = (r : ZMod (p ^ N)) + (p : ZMod (p ^ N)) * (q : ZMod (p ^ N)) := by
      rw [← ZMod.natCast_zmod_val u.val, ← Nat.mod_add_div u.val.val p]; push_cast; rfl
    dsimp only
    rw [hu, hcast, pow_succ]; ring
  · refine ⟨⟨(j : ZMod (p ^ N)) + (p : ZMod (p ^ N)) * v.val⟩, ?_⟩
    dsimp only
    rw [hv, pow_succ]; ring

/-- The $p$ child balls at depth $k + 1$ of a depth-$k$ ball ($k < N$) in `TruncSpace p N` are
pairwise disjoint. -/
theorem pairwiseDisjoint_truncBall_children {N k : ℕ} (hk : k < N) (a : TruncSpace p N) :
    (Finset.range p : Set ℕ).PairwiseDisjoint fun j ↦
      truncBall p N (k + 1) ⟨a.val + (p : ZMod (p ^ N)) ^ k * (j : ZMod (p ^ N))⟩ := by
  intro j₁ hj₁ j₂ hj₂ hne
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [truncBall_eq_coset] at hz₁ hz₂
  rcases hz₁ with ⟨u₁, hu₁⟩
  rcases hz₂ with ⟨u₂, hu₂⟩
  have : NeZero (p ^ N) := ⟨(pow_pos hp.out.pos N).ne'⟩
  have hdiff : ((((p ^ k : ℕ) : ℤ) * ((j₁ : ℤ) - j₂) : ℤ) : ZMod (p ^ N)) =
      (p : ZMod (p ^ N)) ^ (k + 1) * (u₂.val - u₁.val) := by
    have h1 : a.val + (p : ZMod (p ^ N)) ^ k * (j₁ : ZMod (p ^ N)) +
        (p : ZMod (p ^ N)) ^ (k + 1) * u₁.val =
        a.val + (p : ZMod (p ^ N)) ^ k * (j₂ : ZMod (p ^ N)) +
        (p : ZMod (p ^ N)) ^ (k + 1) * u₂.val := hu₁.symm.trans hu₂
    calc ((((p ^ k : ℕ) : ℤ) * ((j₁ : ℤ) - j₂) : ℤ) : ZMod (p ^ N))
        = (p : ZMod (p ^ N)) ^ k * ((j₁ : ZMod (p ^ N)) - j₂) := by push_cast; rfl
      _ = (p : ZMod (p ^ N)) ^ (k + 1) * (u₂.val - u₁.val) := by linear_combination h1
  have hdvd_int := pow_dvd_int_of_zmod_eq_pow_mul hk hdiff
  have hp_dvd_diff : (p : ℤ) ∣ (j₁ : ℤ) - j₂ := by
    rw [Nat.cast_pow, pow_succ] at hdvd_int
    exact (mul_dvd_mul_iff_left (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mp hdvd_int
  have hj_lt : Int.natAbs ((j₁ : ℤ) - j₂) < p := by omega
  have hzero : Int.natAbs ((j₁ : ℤ) - j₂) = 0 :=
    Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hp_dvd_diff) hj_lt
  exact hne (by omega)

variable (p) in
/-- The finite admissible ball family $\mathcal{B}_N$ on $\mathbb{X}_N$, consisting of all closed
ultrametric balls of depth $k \le N$. -/
noncomputable def truncBallFamily (N : ℕ) : Set (Set (TruncSpace p N)) :=
  {B | ∃ k ≤ N, ∃ a : TruncSpace p N, B = truncBall p N k a}

variable (p) in
/-- Equational unfolding of `PadicLearning.truncBallFamily`. -/
theorem truncBallFamily_def (N : ℕ) :
    truncBallFamily p N = {B | ∃ k ≤ N, ∃ a : TruncSpace p N, B = truncBall p N k a} := rfl

@[simp, grind =]
theorem mem_truncBallFamily_iff {N : ℕ} {B : Set (TruncSpace p N)} :
    B ∈ truncBallFamily p N ↔ ∃ k ≤ N, ∃ a : TruncSpace p N, B = truncBall p N k a := Iff.rfl

/-- Every ball of depth $k \le N$ belongs to $\mathcal{B}_N$. -/
theorem truncBall_mem_truncBallFamily {N k : ℕ} (hk : k ≤ N) (a : TruncSpace p N) :
    truncBall p N k a ∈ truncBallFamily p N :=
  ⟨k, hk, a, rfl⟩

variable (p) in
/-- The full space `Set.univ` belongs to $\mathcal{B}_N$ (at depth $0$). -/
theorem univ_mem_truncBallFamily (N : ℕ) :
    (Set.univ : Set (TruncSpace p N)) ∈ truncBallFamily p N :=
  ⟨0, Nat.zero_le N, 0, (truncBall_zero_eq_univ (0 : TruncSpace p N)).symm⟩

/-- Every singleton `{a}` belongs to $\mathcal{B}_N$ (at depth $N$). -/
theorem singleton_mem_truncBallFamily {N : ℕ} (a : TruncSpace p N) :
    ({a} : Set (TruncSpace p N)) ∈ truncBallFamily p N :=
  ⟨N, le_rfl, a, (truncBall_eq_singleton_self a).symm⟩

variable (p) in
/-- The ball family $\mathcal{B}_N$ is finite. -/
theorem finite_truncBallFamily (N : ℕ) : (truncBallFamily p N).Finite :=
  Set.toFinite _

/-- Every ball $B \in \mathcal{B}_N$ has a unique depth $k \le N$. -/
theorem existsUnique_depth_of_mem_truncBallFamily {N : ℕ} {B : Set (TruncSpace p N)}
    (hB : B ∈ truncBallFamily p N) : ∃! k, k ≤ N ∧ ∃ a : TruncSpace p N, B = truncBall p N k a := by
  rcases hB with ⟨k, hk, a, rfl⟩
  refine ⟨k, ⟨hk, a, rfl⟩, fun k' ⟨hk', b, hb⟩ ↦ ?_⟩
  exact (truncBall_depth_unique hk hk' hb).symm

/-- Truncation preservation of inclusions (Proposition 4.1): for depths $k_1, k_2 \le N$,
$\pi_N$ preserves closed-ball inclusions in both directions. -/
theorem truncProj_image_closedBall_subset_iff {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N)
    (a₁ a₂ : ℤ_[p]) :
    truncBall p N k₁ (truncProj p N a₁) ⊆ truncBall p N k₂ (truncProj p N a₂) ↔
      Metric.closedBall a₁ ((p : ℝ) ^ (-(k₁ : ℤ))) ⊆
        Metric.closedBall a₂ ((p : ℝ) ^ (-(k₂ : ℤ))) := by
  rw [← truncProj_preimage_truncBall hk₁ a₁, ← truncProj_preimage_truncBall hk₂ a₂]
  exact (truncProj_surjective p N).preimage_subset_preimage_iff.symm

/-- Truncation preservation of strict refinements: for depths $k_1, k_2 \le N$, $\pi_N$ preserves
strict closed-ball inclusions in both directions. -/
theorem truncProj_image_closedBall_ssubset_iff {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N)
    (a₁ a₂ : ℤ_[p]) :
    truncBall p N k₁ (truncProj p N a₁) ⊂ truncBall p N k₂ (truncProj p N a₂) ↔
      Metric.closedBall a₁ ((p : ℝ) ^ (-(k₁ : ℤ))) ⊂
        Metric.closedBall a₂ ((p : ℝ) ^ (-(k₂ : ℤ))) := by
  simp only [Set.ssubset_iff_subset_ne, ne_eq,
    truncProj_image_closedBall_subset_iff hk₁ hk₂ a₁ a₂]
  refine and_congr_right fun _ ↦ not_congr ?_
  rw [← truncProj_preimage_truncBall hk₁ a₁, ← truncProj_preimage_truncBall hk₂ a₂]
  exact (truncProj_surjective p N).preimage_injective.eq_iff.symm

/-- Truncation preservation of separations (Proposition 4.1): for depths $k_1, k_2 \le N$,
two closed balls in $\mathbb{Z}_p$ are disjoint if and only if their $\pi_N$-images in
$\mathbb{X}_N$ are disjoint. -/
theorem truncProj_image_closedBall_disjoint_iff {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N)
    (a₁ a₂ : ℤ_[p]) :
    Disjoint (truncBall p N k₁ (truncProj p N a₁)) (truncBall p N k₂ (truncProj p N a₂)) ↔
      Disjoint (Metric.closedBall a₁ ((p : ℝ) ^ (-(k₁ : ℤ))))
        (Metric.closedBall a₂ ((p : ℝ) ^ (-(k₂ : ℤ)))) := by
  rw [← truncProj_preimage_truncBall hk₁ a₁, ← truncProj_preimage_truncBall hk₂ a₂,
    Set.disjoint_iff, Set.disjoint_iff, ← Set.preimage_inter]
  refine ⟨fun h ↦ Set.preimage_mono h, fun h ↦ ?_⟩
  rw [Set.subset_empty_iff] at h ⊢
  exact (truncProj_surjective p N).preimage_injective (h.trans Set.preimage_empty.symm)

private lemma appr_eq_iff_forall_digit_eq {k : ℕ} {x a : ℤ_[p]} :
    x.appr k = a.appr k ↔ ∀ j < k, x.digit j = a.digit j := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have hm : x.appr (j + 1) = a.appr (j + 1) := by
      rw [← PadicInt.appr_mod_pow x hj, ← PadicInt.appr_mod_pow a hj, h]
    rw [PadicInt.digit_eq_appr_div, PadicInt.digit_eq_appr_div, hm]
  · rw [PadicInt.appr_eq_sum_digit_mul_pow, PadicInt.appr_eq_sum_digit_mul_pow]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

/-- For $k \le N$, $\pi_N(x)$ lies in the depth-$k$ ball around $\pi_N(a)$ if and only if the
first $k$ canonical base-$p$ digits of $x$ and $a$ coincide. -/
theorem truncProj_mem_truncBall_iff_forall_digit_eq {N k : ℕ} (hk : k ≤ N) (x a : ℤ_[p]) :
    truncProj p N x ∈ truncBall p N k (truncProj p N a) ↔ ∀ j < k, x.digit j = a.digit j := by
  have hx : truncProj p N x ∈ truncBall p N k (truncProj p N a) ↔
      x ∈ Metric.closedBall a ((p : ℝ) ^ (-(k : ℤ))) := by
    rw [← truncProj_preimage_truncBall hk a, Set.mem_preimage]
  rw [hx, Metric.mem_closedBall, ← truncProj_eq_iff_dist_le k, TruncSpace.ext_iff, val_truncProj,
    val_truncProj, ← (ZMod.val_injective (p ^ k)).eq_iff, PadicInt.val_toZModPow_eq_appr,
    PadicInt.val_toZModPow_eq_appr, appr_eq_iff_forall_digit_eq]

/-- Two $p$-adic integers have the same level-$N$ truncation $\pi_N$ if and only if their first
$N$ canonical base-$p$ digits coincide. -/
theorem truncProj_eq_iff_forall_digit_eq (N : ℕ) (x a : ℤ_[p]) :
    truncProj p N x = truncProj p N a ↔ ∀ j < N, x.digit j = a.digit j := by
  rw [← truncProj_mem_truncBall_iff_forall_digit_eq (le_rfl : N ≤ N) x a,
    truncBall_eq_singleton_self, Set.mem_singleton_iff]

end TruncBalls

section Witnesses

/-- Concrete non-vacuity check on $\mathbb{X}_3 = \mathbb{Z}/2^3\mathbb{Z}$: distinct elements
`0` and `4` have quotient ultrametric distance $2^{-2}$. -/
example : dist (0 : TruncSpace 2 3) 4 = (2 : ℝ) ^ (-2 : ℤ) := by
  rw [TruncSpace.dist_def, truncDist_of_ne (by decide)]
  have hval : ((0 : TruncSpace 2 3).val - (4 : TruncSpace 2 3).val).val = 4 := by decide
  rw [hval, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  norm_num

/-- Concrete non-vacuity check: on $\mathbb{X}_3 = \mathbb{Z}/2^3\mathbb{Z}$, the depth-$1$ ball
around `0` has cardinality $2^{3 - 1} = 4$. -/
example : (truncBall 2 3 1 0).ncard = 4 := by
  simpa using card_truncBall (p := 2) (N := 3) (k := 1) (by decide) 0

end Witnesses

end PadicLearning
