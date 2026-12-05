module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Papers.arxiv_2608_16516.MonnaDilation

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Pontryagin Dual, Annihilator Chain, Rademacher Characters, and Dual Dilation

This module formalizes the Pontryagin dual group $X = \widehat{G}$ of the locally compact $p$-adic
Vilenkin group `VilenkinGroup p`, the ascending chain of compact open annihilator subgroups
$(G_n^\bot)_{n \in \mathbb{Z}}$ \eqref{eq1.3}, the Rademacher character system
$(r_n)_{n \in \mathbb{Z}}$, and the dual dilation automorphism $\chi \mapsto \chi\mathcal{A}$.

## Main declarations

- `Papers.arxiv_2608_16516.VilenkinDual`, `Papers.arxiv_2608_16516.charPair`:
  Pontryagin dual $X = \widehat{G}$ and character pairing $(\chi, x) \in \mathbb{C}$.
- `Papers.arxiv_2608_16516.dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.dualAnnihilatorSubgroup_mono`,
  `Papers.arxiv_2608_16516.isOpen_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.isClosed_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.isCompact_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.iUnion_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.iInter_dualAnnihilatorSubgroup`: ascending chain of compact open
  annihilator subgroups $G_n^\bot$ \eqref{eq1.3}.
- `Papers.arxiv_2608_16516.omegaCircle`, `Papers.arxiv_2608_16516.rademacherChar`,
  `Papers.arxiv_2608_16516.rademacherChar_pow_p`,
  `Papers.arxiv_2608_16516.rademacherChar_mem_dualAnnihilatorSubgroup_succ`,
  `Papers.arxiv_2608_16516.rademacherChar_notMem_dualAnnihilatorSubgroup`,
  `Papers.arxiv_2608_16516.existsUnique_dualAnnihilatorSubgroup_succ_decomp`,
  `Papers.arxiv_2608_16516.dualAnnihilatorQuotEquiv`,
  `Papers.arxiv_2608_16516.natCard_dualAnnihilatorSubgroup_quot`: primitive $p$-th root of unity,
  Rademacher system $(r_n)_{n \in \mathbb{Z}}$, and index-$p$ quotients $G_{n+1}^\bot / G_n^\bot$.
- `Papers.arxiv_2608_16516.dilateDual`,
  `Papers.arxiv_2608_16516.dilateDual_rademacherChar`,
  `Papers.arxiv_2608_16516.image_dilateDual_dualAnnihilatorSubgroup`: dual dilation
  automorphism $\chi \mapsto \chi\mathcal{A}$.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 143--207
and 223--233).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2608_16516

/-! ### Pontryagin Dual and Character Pairing -/

/-- When `p ≠ 0`, `VilenkinGroup p` is locally compact (having compact open neighborhood `G_0`). -/
instance instLocallyCompactSpaceVilenkinGroup (p : ℕ) [NeZero p] :
    LocallyCompactSpace (VilenkinGroup p) :=
  (isCompact_filtrationSubgroup p 0).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((isOpen_filtrationSubgroup p 0).mem_nhds (zero_mem _))

noncomputable section

/-- The Pontryagin dual group $X = \widehat{G}$ of `VilenkinGroup p`. -/
def VilenkinDual (p : ℕ) :=
  PontryaginDual (Multiplicative (VilenkinGroup p))

instance (p : ℕ) : CommGroup (VilenkinDual p) :=
  inferInstanceAs (CommGroup (PontryaginDual (Multiplicative (VilenkinGroup p))))

instance (p : ℕ) : TopologicalSpace (VilenkinDual p) :=
  inferInstanceAs (TopologicalSpace (PontryaginDual (Multiplicative (VilenkinGroup p))))

instance (p : ℕ) : T2Space (VilenkinDual p) :=
  inferInstanceAs (T2Space (PontryaginDual (Multiplicative (VilenkinGroup p))))

instance (p : ℕ) : IsTopologicalGroup (VilenkinDual p) :=
  inferInstanceAs (IsTopologicalGroup (PontryaginDual (Multiplicative (VilenkinGroup p))))

instance (p : ℕ) [NeZero p] : LocallyCompactSpace (VilenkinDual p) :=
  inferInstanceAs (LocallyCompactSpace (PontryaginDual (Multiplicative (VilenkinGroup p))))

instance (p : ℕ) : FunLike (VilenkinDual p) (Multiplicative (VilenkinGroup p)) Circle :=
  inferInstanceAs (FunLike (PontryaginDual (Multiplicative (VilenkinGroup p))) _ _)

instance (p : ℕ) :
    ContinuousMapClass (VilenkinDual p) (Multiplicative (VilenkinGroup p)) Circle :=
  inferInstanceAs (ContinuousMapClass (PontryaginDual (Multiplicative (VilenkinGroup p))) _ _)

instance (p : ℕ) : MonoidHomClass (VilenkinDual p) (Multiplicative (VilenkinGroup p)) Circle :=
  inferInstanceAs (MonoidHomClass (PontryaginDual (Multiplicative (VilenkinGroup p))) _ _)

end

/-- The canonical Borel measurable space on `VilenkinDual p`. -/
instance instMeasurableSpaceVilenkinDual (p : ℕ) : MeasurableSpace (VilenkinDual p) :=
  borel (VilenkinDual p)

/-- `VilenkinDual p` is a Borel space. -/
instance instBorelSpaceVilenkinDual (p : ℕ) : BorelSpace (VilenkinDual p) :=
  ⟨rfl⟩

/-- Multiplication in `VilenkinDual p` evaluates pointwise. -/
@[simp]
theorem vilenkinDual_mul_apply (p : ℕ) (χ₁ χ₂ : VilenkinDual p)
    (x : Multiplicative (VilenkinGroup p)) :
    (χ₁ * χ₂) x = χ₁ x * χ₂ x :=
  rfl

/-- Inversion in `VilenkinDual p` evaluates pointwise. -/
@[simp]
theorem vilenkinDual_inv_apply (p : ℕ) (χ : VilenkinDual p)
    (x : Multiplicative (VilenkinGroup p)) :
    χ⁻¹ x = (χ x)⁻¹ :=
  rfl

/-- Natural-number powers in `VilenkinDual p` evaluate pointwise. -/
@[simp]
theorem vilenkinDual_pow_apply (p : ℕ) (χ : VilenkinDual p) (n : ℕ)
    (x : Multiplicative (VilenkinGroup p)) :
    (χ ^ n) x = χ x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, vilenkinDual_mul_apply, ih]

/-- The complex-valued character pairing $(\chi, x) = \chi(x) \in \mathbb{C}$ for
`χ : VilenkinDual p` and `x : VilenkinGroup p`. -/
noncomputable def charPair (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) : ℂ :=
  ((χ (Multiplicative.ofAdd x) : Circle) : ℂ)

/-- Definitional unfolding of `charPair`. -/
theorem charPair_def (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p χ x = ((χ (Multiplicative.ofAdd x) : Circle) : ℂ) :=
  rfl

@[simp]
theorem charPair_one_left (p : ℕ) (x : VilenkinGroup p) :
    charPair p 1 x = 1 :=
  rfl

@[simp]
theorem charPair_zero_right (p : ℕ) (χ : VilenkinDual p) :
    charPair p χ 0 = 1 := by
  simp [charPair_def]

@[simp]
theorem charPair_mul_left (p : ℕ) (χ₁ χ₂ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p (χ₁ * χ₂) x = charPair p χ₁ x * charPair p χ₂ x := by
  rw [charPair_def, charPair_def, charPair_def, vilenkinDual_mul_apply]
  exact Circle.coe_mul _ _

@[simp]
theorem charPair_inv_left (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p χ⁻¹ x = star (charPair p χ x) := by
  rw [charPair_def, charPair_def, vilenkinDual_inv_apply, Circle.coe_inv]
  refine inv_eq_of_mul_eq_one_right ?_
  have hnorm := Circle.norm_coe (χ (Multiplicative.ofAdd x))
  have hsq : Complex.normSq ((χ (Multiplicative.ofAdd x) : Circle) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  change ((χ (Multiplicative.ofAdd x) : Circle) : ℂ) *
    starRingEnd ℂ ((χ (Multiplicative.ofAdd x) : Circle) : ℂ) = 1
  rw [Complex.mul_conj, hsq, Complex.ofReal_one]

@[simp]
theorem charPair_add_right (p : ℕ) (χ : VilenkinDual p) (x y : VilenkinGroup p) :
    charPair p χ (x + y) = charPair p χ x * charPair p χ y := by
  rw [charPair_def, charPair_def, charPair_def, ofAdd_add, map_mul]
  exact Circle.coe_mul _ _

@[simp]
theorem charPair_neg_right (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p χ (-x) = star (charPair p χ x) := by
  rw [charPair_def, ofAdd_neg, map_inv]
  exact charPair_inv_left p χ x

@[simp]
theorem charPair_nsmul_right (p : ℕ) (χ : VilenkinDual p) (a : ℕ) (x : VilenkinGroup p) :
    charPair p χ (a • x) = charPair p χ x ^ a := by
  rw [charPair_def, charPair_def, ofAdd_nsmul, map_pow]
  exact Circle.coe_pow _ _

@[simp]
theorem charPair_pow_left (p : ℕ) (χ : VilenkinDual p) (a : ℕ) (x : VilenkinGroup p) :
    charPair p (χ ^ a) x = charPair p χ x ^ a := by
  rw [charPair_def, charPair_def, vilenkinDual_pow_apply]
  exact Circle.coe_pow _ _

@[simp]
theorem norm_charPair (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    ‖charPair p χ x‖ = 1 :=
  Circle.norm_coe _

@[simp]
theorem charPair_mul_star_self (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p χ x * starRingEnd ℂ (charPair p χ x) = 1 := by
  rw [← RCLike.star_def, ← charPair_inv_left, ← charPair_mul_left, mul_inv_cancel,
    charPair_one_left]

@[simp]
theorem star_charPair_mul_self (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    starRingEnd ℂ (charPair p χ x) * charPair p χ x = 1 := by
  rw [mul_comm, charPair_mul_star_self]

theorem continuous_charPair_left (p : ℕ) (x : VilenkinGroup p) :
    Continuous (fun χ : VilenkinDual p ↦ charPair p χ x) := by
  let ev : VilenkinDual p → C(Multiplicative (VilenkinGroup p), Circle) := fun χ ↦ χ.toContinuousMap
  have hev : Continuous ev := continuous_induced_dom
  exact continuous_subtype_val.comp
    ((continuous_eval_const (F := C(Multiplicative (VilenkinGroup p), Circle))
      (Multiplicative.ofAdd x)).comp hev)

theorem continuous_charPair_right (p : ℕ) (χ : VilenkinDual p) :
    Continuous (fun x : VilenkinGroup p ↦ charPair p χ x) :=
  continuous_subtype_val.comp (map_continuous χ)

/-! ### Annihilator Chain $G_n^\bot$ -/

/-- The annihilator subgroup $G_n^\bot = \{\chi \in X : \forall x \in G_n,\, (\chi, x) = 1\}$
of `filtrationSubgroup p n`. -/
def dualAnnihilatorSubgroup (p : ℕ) (n : ℤ) : Subgroup (VilenkinDual p) where
  carrier := {χ | ∀ x ∈ filtrationSubgroup p n, charPair p χ x = 1}
  one_mem' _ _ := rfl
  mul_mem' hχ hψ x hx := by simp [hχ x hx, hψ x hx]
  inv_mem' hχ x hx := by simp [hχ x hx]

/-- Definitional carrier of `dualAnnihilatorSubgroup p n`. -/
theorem dualAnnihilatorSubgroup_def (p : ℕ) (n : ℤ) :
    (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      {χ | ∀ x ∈ filtrationSubgroup p n, charPair p χ x = 1} :=
  rfl

/-- Membership characterization for `dualAnnihilatorSubgroup p n`. -/
@[simp, grind =]
theorem mem_dualAnnihilatorSubgroup_iff (p : ℕ) (n : ℤ) (χ : VilenkinDual p) :
    χ ∈ dualAnnihilatorSubgroup p n ↔ ∀ x ∈ filtrationSubgroup p n, charPair p χ x = 1 :=
  Iff.rfl

/-- The annihilator subgroups form an ascending chain: `m ≤ n → G_m^\bot ≤ G_n^\bot`. -/
theorem dualAnnihilatorSubgroup_mono (p : ℕ) {m n : ℤ} (hmn : m ≤ n) :
    dualAnnihilatorSubgroup p m ≤ dualAnnihilatorSubgroup p n :=
  fun _ hχ x hx ↦ hχ x (filtrationSubgroup_anti p hmn hx)

/-- Every annihilator subgroup $G_n^\bot$ is open in `VilenkinDual p` when `p ≠ 0`. -/
theorem isOpen_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ) :
    IsOpen (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  let K : Set (Multiplicative (VilenkinGroup p)) :=
    Multiplicative.ofAdd '' (filtrationSubgroup p n : Set (VilenkinGroup p))
  have hK : IsCompact K := (isCompact_filtrationSubgroup p n).image continuous_id
  let V : Set (VilenkinDual p) := {χ | Set.MapsTo χ K (Circle.centeredArc (Real.pi / 2))}
  have hVopen : IsOpen V :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK
      (Circle.isOpen_centeredArc (Real.pi / 2)))
  have hVeq : V = (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
    ext χ
    simp only [V, K, Set.mem_ofPred_eq, Set.MapsTo, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe, mem_dualAnnihilatorSubgroup_iff, charPair_def,
      Circle.coe_eq_one]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ ?_
      have hk : k • x ∈ filtrationSubgroup p n := (filtrationSubgroup p n).nsmul_mem hx k
      have hmap := h (k • x) hk
      rwa [ofAdd_nsmul, map_pow] at hmap
    · rw [h x hx, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
  rwa [← hVeq]

/-- Every annihilator subgroup $G_n^\bot$ is closed in `VilenkinDual p` when `p ≠ 0`. -/
theorem isClosed_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ) :
    IsClosed (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) :=
  (dualAnnihilatorSubgroup p n).isClosed_of_isOpen (isOpen_dualAnnihilatorSubgroup p n)

/-- Every annihilator subgroup $G_n^\bot$ is clopen in `VilenkinDual p` when `p ≠ 0`. -/
theorem isClopen_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ) :
    IsClopen (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) :=
  ⟨isClosed_dualAnnihilatorSubgroup p n, isOpen_dualAnnihilatorSubgroup p n⟩

/-- Every annihilator subgroup $G_n^\bot$ is Borel measurable when `p ≠ 0`. -/
@[measurability]
theorem measurableSet_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ) :
    MeasurableSet (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) :=
  (isOpen_dualAnnihilatorSubgroup p n).measurableSet

private noncomputable def quotDualToDual (p : ℕ) (n : ℤ) :
    PontryaginDual (Multiplicative (VilenkinGroup p ⧸ filtrationSubgroup p n)) →ₜ*
      VilenkinDual p :=
  PontryaginDual.map
    { toFun := fun x : Multiplicative (VilenkinGroup p) ↦
        Multiplicative.ofAdd (QuotientAddGroup.mk x.toAdd)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := QuotientAddGroup.continuous_mk (N := filtrationSubgroup p n) }

private lemma continuous_quotDualToDual (p : ℕ) (n : ℤ) :
    Continuous (quotDualToDual p n) :=
  map_continuous (quotDualToDual p n)

private lemma range_quotDualToDual (p : ℕ) (n : ℤ) :
    Set.range (quotDualToDual p n) = (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  ext χ
  simp only [Set.mem_range, SetLike.mem_coe, mem_dualAnnihilatorSubgroup_iff, charPair_def,
    Circle.coe_eq_one]
  refine ⟨?_, fun hχ ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (Multiplicative.ofAdd (QuotientAddGroup.mk x)) = 1
    rw [(QuotientAddGroup.eq_zero_iff x).mpr hx, ofAdd_zero, map_one]
  · have : DiscreteTopology (VilenkinGroup p ⧸ filtrationSubgroup p n) :=
      QuotientAddGroup.discreteTopology (isOpen_filtrationSubgroup p n)
    let rawLift : (VilenkinGroup p ⧸ filtrationSubgroup p n) → Additive Circle :=
      QuotientAddGroup.lift (filtrationSubgroup p n)
        { toFun := fun x ↦ Additive.ofMul (χ (Multiplicative.ofAdd x))
          map_zero' := by simp
          map_add' := fun x y ↦ by rw [ofAdd_add, map_mul, ofMul_mul] }
        (fun x hx ↦ by
          change Additive.ofMul (χ (Multiplicative.ofAdd x)) = 0
          rw [hχ x hx, ofMul_one])
    let ψ : PontryaginDual (Multiplicative (VilenkinGroup p ⧸ filtrationSubgroup p n)) :=
      { toFun := fun q ↦ Additive.toMul (rawLift q.toAdd)
        map_one' := by simp [rawLift]
        map_mul' := fun q₁ q₂ ↦ by
          obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective (s := filtrationSubgroup p n) q₁.toAdd
          obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective (s := filtrationSubgroup p n) q₂.toAdd
          change Additive.toMul (rawLift (QuotientAddGroup.mk (x₁ + x₂))) =
            Additive.toMul (rawLift (QuotientAddGroup.mk x₁)) *
              Additive.toMul (rawLift (QuotientAddGroup.mk x₂))
          simp [rawLift]
        continuous_toFun := continuous_of_discreteTopology }
    refine ⟨ψ, PontryaginDual.ext fun x ↦ ?_⟩
    change Additive.toMul (rawLift (QuotientAddGroup.mk x.toAdd)) = χ x
    simp [rawLift]

/-- Every annihilator subgroup $G_n^\bot$ is compact. -/
theorem isCompact_dualAnnihilatorSubgroup (p : ℕ) (n : ℤ) :
    IsCompact (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  have : DiscreteTopology (VilenkinGroup p ⧸ filtrationSubgroup p n) :=
    QuotientAddGroup.discreteTopology (isOpen_filtrationSubgroup p n)
  rw [← range_quotDualToDual]
  exact isCompact_range (continuous_quotDualToDual p n)

/-- Every character `χ : VilenkinDual p` belongs to `dualAnnihilatorSubgroup p n` for some
`n : ℤ`. -/
theorem exists_dualAnnihilatorSubgroup_mem {p : ℕ} (χ : VilenkinDual p) :
    ∃ n : ℤ, χ ∈ dualAnnihilatorSubgroup p n := by
  have hcont : Continuous (fun x : VilenkinGroup p ↦ χ (Multiplicative.ofAdd x)) :=
    map_continuous χ
  have h0 : χ (Multiplicative.ofAdd (0 : VilenkinGroup p)) = 1 := map_one χ
  have hnhds : (fun x : VilenkinGroup p ↦ χ (Multiplicative.ofAdd x)) ⁻¹'
      Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : VilenkinGroup p) :=
    hcont.continuousAt.preimage_mem_nhds
      ((Circle.isOpen_centeredArc (Real.pi / 2)).mem_nhds
        (by rw [h0, Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]))
  rw [(nhds_zero_hasBasis_filtrationSubgroup p).mem_iff] at hnhds
  obtain ⟨n, -, hn⟩ := hnhds
  refine ⟨n, fun x hx ↦ Circle.coe_eq_one.mpr ?_⟩
  refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ ?_
  have hk : k • x ∈ filtrationSubgroup p n := (filtrationSubgroup p n).nsmul_mem hx k
  have hmem := hn hk
  rwa [Set.mem_preimage, ofAdd_nsmul, map_pow] at hmem

/-- The annihilator subgroups cover the entire Pontryagin dual: `⋃ n, G_n^\bot = univ`. -/
theorem iUnion_dualAnnihilatorSubgroup (p : ℕ) :
    ⋃ n : ℤ, (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) = Set.univ := by
  refine Set.eq_univ_of_forall fun χ ↦ ?_
  obtain ⟨n, hn⟩ := exists_dualAnnihilatorSubgroup_mem χ
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The annihilator subgroups have trivial intersection: `⋂ n, G_n^\bot = {1}`. -/
theorem iInter_dualAnnihilatorSubgroup (p : ℕ) :
    ⋂ n : ℤ, (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) = {1} := by
  ext χ
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_dualAnnihilatorSubgroup_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hχ ↦ PontryaginDual.ext fun x ↦ ?_, fun hχ n x _ ↦ by simp [hχ]⟩
  change χ x = 1
  obtain ⟨n, hn⟩ := exists_lower_bound x.toAdd
  exact Circle.coe_eq_one.mp (hχ n x.toAdd hn)

/-- `VilenkinDual p` has a second-countable topology when `p ≠ 0`. -/
instance instSecondCountableTopologyVilenkinDual (p : ℕ) [NeZero p] :
    SecondCountableTopology (VilenkinDual p) := by
  let U : ℤ → Set (VilenkinDual p) := fun n ↦
    (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))
  have hU_open : ∀ n : ℤ, IsOpen (U n) := isOpen_dualAnnihilatorSubgroup p
  have hU_sc : ∀ n : ℤ, SecondCountableTopology (U n) := fun n ↦ by
    have : DiscreteTopology (VilenkinGroup p ⧸ filtrationSubgroup p n) :=
      QuotientAddGroup.discreteTopology (isOpen_filtrationSubgroup p n)
    obtain ⟨s, hs_count, hs_dense⟩ :=
      TopologicalSpace.exists_countable_dense (VilenkinGroup p ⧸ filtrationSubgroup p n)
    have huniv : s = Set.univ := by
      rw [← hs_dense.closure_eq, (isClosed_discrete s).closure_eq]
    have : Countable s := hs_count.to_subtype
    have : Countable (VilenkinGroup p ⧸ filtrationSubgroup p n) :=
      Function.Surjective.countable (f := fun x : s ↦ x.1) fun y ↦
        ⟨⟨y, huniv ▸ Set.mem_univ y⟩, rfl⟩
    let Q := Multiplicative (VilenkinGroup p ⧸ filtrationSubgroup p n)
    have : Countable Q := Function.Injective.countable (f := Multiplicative.toAdd) fun _ _ h ↦ h
    have : SecondCountableTopology Q :=
      ⟨⟨Set.range Set.singleton, Set.countable_range _, by
        convert (isTopologicalBasis_singletons Q).eq_generateFrom using 2
        ext t
        simp only [Set.mem_range, Set.mem_ofPred_eq, eq_comm]
        rfl⟩⟩
    have : SecondCountableTopology C(Q, Circle) :=
      (ContinuousMap.homeoFnOfDiscrete (X := Q) (Y := Circle)).isInducing.secondCountableTopology
    let toFunMap : PontryaginDual Q → C(Q, Circle) := fun ψ ↦ ψ.toContinuousMap
    have h1 : Topology.IsInducing toFunMap := ⟨rfl⟩
    have hsc_dual : SecondCountableTopology (PontryaginDual Q) :=
      h1.secondCountableTopology
    have hbij : Function.Bijective (Set.codRestrict (quotDualToDual p n) (U n) fun ψ ↦ by
        dsimp only [U]
        rw [← range_quotDualToDual]
        exact Set.mem_range_self ψ) := by
      refine ⟨fun ψ₁ ψ₂ h ↦ ?_, fun ⟨χ, hχ⟩ ↦ ?_⟩
      · have h' : quotDualToDual p n ψ₁ = quotDualToDual p n ψ₂ := congr_arg Subtype.val h
        refine PontryaginDual.ext fun q ↦ ?_
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s := filtrationSubgroup p n) q.toAdd
        exact DFunLike.congr_fun h' (Multiplicative.ofAdd x)
      · dsimp only [U] at hχ
        rw [← range_quotDualToDual] at hχ
        obtain ⟨ψ, rfl⟩ := hχ
        exact ⟨ψ, rfl⟩
    let e : PontryaginDual Q ≃ₜ U n :=
      (Equiv.ofBijective _ hbij).toHomeomorphOfIsInducing
        (IsInducing.subtypeVal.of_comp_iff.mp
          ((continuous_quotDualToDual p n).isClosedEmbedding (fun ψ₁ ψ₂ h ↦ by
            refine PontryaginDual.ext fun q ↦ ?_
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s := filtrationSubgroup p n) q.toAdd
            exact DFunLike.congr_fun h (Multiplicative.ofAdd x))).isInducing)
    exact e.symm.isInducing.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open
    (iUnion_dualAnnihilatorSubgroup p)

/-! ### Rademacher Characters $r_n$ -/

/-- Primitive $p$-th root of unity $\omega_p = \exp(2\pi i / p)$ in `Circle`. -/
noncomputable def omegaCircle (p : ℕ) : Circle :=
  Circle.exp (2 * Real.pi / p)

@[simp]
theorem omegaCircle_pow_self (p : ℕ) [NeZero p] :
    omegaCircle p ^ p = 1 := by
  rw [omegaCircle, ← Circle.exp_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)), Circle.exp_two_pi]

theorem omegaCircle_ne_one {p : ℕ} (hp : 1 < p) :
    omegaCircle p ≠ 1 := by
  intro h
  rw [omegaCircle, Circle.exp_eq_one] at h
  obtain ⟨k, hk⟩ := h
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk_eq : (k : ℝ) * (p : ℝ) = 1 := by
    have h1 : (k : ℝ) * (2 * Real.pi) * p = 2 * Real.pi := by
      rw [← hk, div_mul_cancel₀ _ hp_pos.ne']
    have h2 : (2 * Real.pi) * ((k : ℝ) * (p : ℝ)) = (2 * Real.pi) * 1 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h2
  have hk_lt1 : (k : ℝ) < 1 := by
    have : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp
    nlinarith
  have hk_gt0 : (0 : ℝ) < k := by
    by_contra hle
    push Not at hle
    have : (k : ℝ) * (p : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp_pos.le
    linarith
  have hk0 : 0 < k := Int.cast_pos.mp hk_gt0
  have hk1 : k < 1 := by exact_mod_cast hk_lt1
  omega

/-- Injectivity of `j ↦ ((omegaCircle p ^ j : Circle) : ℂ)` on `Fin p` when `1 < p`. -/
theorem omegaCircle_pow_injective_fin {p : ℕ} (hp : 1 < p) :
    Function.Injective (fun j : Fin p ↦ ((omegaCircle p ^ j.1 : Circle) : ℂ)) := by
  have : NeZero p := ⟨by omega⟩
  have horder : ∀ m : ℕ, m < p → omegaCircle p ^ m = 1 → m = 0 := by
    intro m hm hpow
    rw [omegaCircle, ← Circle.exp_nsmul, Circle.exp_eq_one] at hpow
    obtain ⟨k, hk⟩ := hpow
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hk_eq : (k : ℝ) * (p : ℝ) = (m : ℝ) := by
      have h1 : (k : ℝ) * (2 * Real.pi) * p = (m : ℝ) * (2 * Real.pi) := by
        calc
          (k : ℝ) * (2 * Real.pi) * p = (m • (2 * Real.pi / (p : ℝ))) * p := by rw [hk]
          _ = (m : ℝ) * (2 * Real.pi) := by
            rw [nsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ hp_pos.ne']
      have h2 : (2 * Real.pi) * ((k : ℝ) * (p : ℝ)) = (2 * Real.pi) * (m : ℝ) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2
    have hm_lt : (m : ℝ) < p := Nat.cast_lt.mpr hm
    have hk_lt1 : (k : ℝ) < 1 := by nlinarith
    have hk_ge0 : (0 : ℝ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have : (k : ℝ) * (p : ℝ) < 0 := mul_neg_of_neg_of_pos hlt hp_pos
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hk0 : k = 0 := by
      have h1 : 0 ≤ k := by exact_mod_cast hk_ge0
      have h2 : k < 1 := by exact_mod_cast hk_lt1
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk_eq
    exact Nat.cast_eq_zero.mp hk_eq.symm
  intro i j hij
  have hceq : omegaCircle p ^ i.1 = omegaCircle p ^ j.1 := Subtype.ext hij
  rcases le_total i.1 j.1 with hle | hle
  · have hdiff : omegaCircle p ^ (j.1 - i.1) = 1 := by
      have : omegaCircle p ^ i.1 * omegaCircle p ^ (j.1 - i.1) = omegaCircle p ^ i.1 * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, hceq, mul_one]
      exact mul_left_cancel this
    have h0 := horder (j.1 - i.1) (by omega) hdiff
    exact Fin.ext (by omega)
  · have hdiff : omegaCircle p ^ (i.1 - j.1) = 1 := by
      have : omegaCircle p ^ j.1 * omegaCircle p ^ (i.1 - j.1) = omegaCircle p ^ j.1 * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, hceq, mul_one]
      exact mul_left_cancel this
    have h0 := horder (i.1 - j.1) (by omega) hdiff
    exact Fin.ext (by omega)

/-- Every `p`-th root of unity in `Circle` is a power `omegaCircle p ^ j.1` for some `j : Fin p`. -/
theorem exists_fin_pow_of_pow_p_eq_one {p : ℕ} (hp : 1 < p) {z : Circle} (hz : z ^ p = 1) :
    ∃ j : Fin p, z = omegaCircle p ^ j.1 := by
  have : NeZero p := ⟨by omega⟩
  open Polynomial in
  let poly : ℂ[X] := X ^ p - 1
  have hpoly_ne : poly ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  let S : Finset ℂ := Finset.univ.image (fun j : Fin p ↦ ((omegaCircle p ^ j.1 : Circle) : ℂ))
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (omegaCircle_pow_injective_fin hp), Finset.card_univ,
      Fintype.card_fin]
  have hSsub : ∀ w ∈ S, w ∈ poly.roots := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨j, -, rfl⟩ := hw
    rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    have h1 : (omegaCircle p ^ j.1) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omegaCircle_pow_self, one_pow]
    exact_mod_cast congr_arg Subtype.val h1
  have hroots_eq : poly.roots.toFinset = S := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ Multiset.mem_toFinset.mpr (hSsub w hw))
      ?_).symm
    calc
      poly.roots.toFinset.card ≤ Multiset.card poly.roots := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ = p := Polynomial.natDegree_X_pow_sub_C 1
      _ = S.card := hScard.symm
  have hz_root : (z : ℂ) ∈ poly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    exact_mod_cast congr_arg Subtype.val hz
  rw [hroots_eq, Finset.mem_image] at hz_root
  obtain ⟨j, -, hj⟩ := hz_root
  exact ⟨j, Subtype.ext hj.symm⟩

lemma omegaCircle_pow_zmod_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    omegaCircle p ^ (a + b).val = omegaCircle p ^ a.val * omegaCircle p ^ b.val := by
  have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
    (Nat.div_add_mod _ p).symm
  rw [ZMod.val_add]
  conv_rhs =>
    rw [← pow_add, hdiv, pow_add, pow_mul, omegaCircle_pow_self, one_pow, one_mul]

/-- The $n$-th Rademacher character $r_n \in G_{n+1}^\bot \setminus G_n^\bot$, mapping
$x \in G$ to $\exp(2\pi i x_n / p)$. -/
noncomputable def rademacherChar (p : ℕ) [NeZero p] (n : ℤ) : VilenkinDual p where
  toFun x := omegaCircle p ^ (x.toAdd n).val
  map_one' := by simp
  map_mul' x y := omegaCircle_pow_zmod_add p (x.toAdd n) (y.toAdd n)
  continuous_toFun := by
    have : DiscreteTopology (ZMod p) := inferInstance
    let f : ZMod p → Circle := fun a ↦ omegaCircle p ^ a.val
    exact (continuous_of_discreteTopology (f := f)).comp
      ((RestrictedProduct.continuous_eval n).comp continuous_toAdd)

/-- Complex evaluation of `rademacherChar p n` at `x : VilenkinGroup p`. -/
theorem charPair_rademacherChar (p : ℕ) [NeZero p] (n : ℤ) (x : VilenkinGroup p) :
    charPair p (rademacherChar p n) x = (omegaCircle p : ℂ) ^ (x n).val :=
  rfl

/-- Every Rademacher character satisfies `r_n ^ p = 1`. -/
@[simp]
theorem rademacherChar_pow_p (p : ℕ) [NeZero p] (n : ℤ) :
    rademacherChar p n ^ p = 1 := by
  refine PontryaginDual.ext fun x ↦ ?_
  change (rademacherChar p n ^ p : VilenkinDual p) x = 1
  rw [vilenkinDual_pow_apply]
  change (omegaCircle p ^ (x.toAdd n).val) ^ p = 1
  rw [← pow_mul, mul_comm, pow_mul, omegaCircle_pow_self, one_pow]

/-- Each Rademacher character $r_n$ lies in $G_{n+1}^\bot$. -/
theorem rademacherChar_mem_dualAnnihilatorSubgroup_succ (p : ℕ) [NeZero p] (n : ℤ) :
    rademacherChar p n ∈ dualAnnihilatorSubgroup p (n + 1) := by
  intro x hx
  rw [charPair_rademacherChar, hx n (lt_add_one n), ZMod.val_zero, pow_zero]

/-- For `1 < p`, $r_n \notin G_n^\bot$. -/
theorem rademacherChar_notMem_dualAnnihilatorSubgroup {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ) :
    rademacherChar p n ∉ dualAnnihilatorSubgroup p n := by
  have : Fact (1 < p) := ⟨hp⟩
  intro h
  have hg : basicElem p n ∈ filtrationSubgroup p n := basicElem_mem_filtrationSubgroup p n
  have h1 := h (basicElem p n) hg
  rw [charPair_rademacherChar, basicElem_apply_self, ZMod.val_one, pow_one] at h1
  exact omegaCircle_ne_one hp (Circle.coe_eq_one.mp h1)

/-- Evaluation of `rademacherChar p n` on `basicElem p n`. -/
@[simp]
theorem charPair_rademacherChar_basicElem_self (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) :
    charPair p (rademacherChar p n) (basicElem p n) = (omegaCircle p : ℂ) := by
  have : Fact (1 < p) := ⟨hp⟩
  rw [charPair_rademacherChar, basicElem_apply_self, ZMod.val_one, pow_one]

/-- Evaluation of `rademacherChar p n` on `basicElem p k` for `k ≠ n`. -/
@[simp]
theorem charPair_rademacherChar_basicElem_of_ne (p : ℕ) [NeZero p] {n k : ℤ} (hkn : k ≠ n) :
    charPair p (rademacherChar p n) (basicElem p k) = 1 := by
  rw [charPair_rademacherChar, basicElem_apply_of_ne p hkn.symm, ZMod.val_zero, pow_zero]

/-- Every character $\chi \in G_{n+1}^\bot$ decomposes uniquely as $\psi \cdot r_n^a$ with
$\psi \in G_n^\bot$ and $a < p$. -/
theorem existsUnique_dualAnnihilatorSubgroup_succ_decomp {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ)
    {χ : VilenkinDual p} (hχ : χ ∈ dualAnnihilatorSubgroup p (n + 1)) :
    ∃! pair : VilenkinDual p × ℕ,
      pair.1 ∈ dualAnnihilatorSubgroup p n ∧ pair.2 < p ∧
        χ = pair.1 * rademacherChar p n ^ pair.2 := by
  have hpow : (χ (Multiplicative.ofAdd (basicElem p n))) ^ p = 1 := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_basicElem_eq_zero, ofAdd_zero, map_one]
  obtain ⟨j, hj⟩ := exists_fin_pow_of_pow_p_eq_one hp hpow
  let ψ : VilenkinDual p := χ * (rademacherChar p n ^ j.1)⁻¹
  have hψ : ψ ∈ dualAnnihilatorSubgroup p n := by
    intro x hx
    have hdecomp : x = (x - (x n).val • basicElem p n) + (x n).val • basicElem p n := by
      abel
    have hrem : x - (x n).val • basicElem p n ∈ filtrationSubgroup p (n + 1) := by
      intro k hk
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk) with hlt | rfl
      · simp [hx k hlt, nsmul_basicElem_apply_of_ne p _ (ne_of_lt hlt)]
      · simp
    have hχ_rem : χ (Multiplicative.ofAdd (x - (x n).val • basicElem p n)) = 1 :=
      Circle.coe_eq_one.mp (hχ _ hrem)
    have hr_rem : rademacherChar p n (Multiplicative.ofAdd (x - (x n).val • basicElem p n)) = 1 :=
      Circle.coe_eq_one.mp (rademacherChar_mem_dualAnnihilatorSubgroup_succ p n _ hrem)
    have hχ_x : χ (Multiplicative.ofAdd x) = (omegaCircle p ^ j.1) ^ (x n).val := by
      conv_lhs => rw [hdecomp]
      rw [ofAdd_add, map_mul, hχ_rem, one_mul, ofAdd_nsmul, map_pow, hj]
    have hr_x : rademacherChar p n (Multiplicative.ofAdd x) = omegaCircle p ^ (x n).val := by
      conv_lhs => rw [hdecomp]
      rw [ofAdd_add, map_mul, hr_rem, one_mul, ofAdd_nsmul, map_pow]
      have hrg : rademacherChar p n (Multiplicative.ofAdd (basicElem p n)) = omegaCircle p :=
        Subtype.ext (charPair_rademacherChar_basicElem_self p hp n)
      rw [hrg]
    have hψ_circle : ψ (Multiplicative.ofAdd x) = 1 := by
      dsimp only [ψ]
      rw [vilenkinDual_mul_apply, vilenkinDual_inv_apply, vilenkinDual_pow_apply, hχ_x, hr_x,
        ← pow_mul, ← pow_mul, mul_comm j.1, mul_inv_cancel]
    exact Circle.coe_eq_one.mpr hψ_circle
  refine ⟨(ψ, j.1), ⟨hψ, j.2, by simp [ψ]⟩, ?_⟩
  rintro ⟨ψ', a'⟩ ⟨hψ', ha', hEq⟩
  have hval : charPair p (ψ' * rademacherChar p n ^ a') (basicElem p n) =
      charPair p (ψ * rademacherChar p n ^ j.1) (basicElem p n) := by
    rw [← hEq]
    simp [ψ]
  rw [charPair_mul_left, hψ' (basicElem p n) (basicElem_mem_filtrationSubgroup p n), one_mul,
    charPair_pow_left, charPair_rademacherChar_basicElem_self p hp n,
    charPair_mul_left, hψ (basicElem p n) (basicElem_mem_filtrationSubgroup p n), one_mul,
    charPair_pow_left, charPair_rademacherChar_basicElem_self p hp n] at hval
  have ha_eq : (⟨a', ha'⟩ : Fin p) = j := omegaCircle_pow_injective_fin hp hval
  have ha_val : a' = j.1 := congr_arg Fin.val ha_eq
  subst ha_val
  have hψ_eq : ψ' = ψ := mul_right_cancel (by rw [← hEq]; simp [ψ])
  exact Prod.ext hψ_eq rfl

/-- Quotient isomorphism `Multiplicative (ZMod p) ≃* (G_{n+1}^\bot / G_n^\bot)` sending `a` to
the coset of `r_n ^ a.val`. -/
noncomputable def dualAnnihilatorQuotEquiv (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) :
    Multiplicative (ZMod p) ≃*
      (dualAnnihilatorSubgroup p (n + 1) ⧸
        (dualAnnihilatorSubgroup p n).comap (dualAnnihilatorSubgroup p (n + 1)).subtype) := by
  let elem : Multiplicative (ZMod p) → dualAnnihilatorSubgroup p (n + 1) := fun a ↦
    ⟨rademacherChar p n ^ a.toAdd.val,
      Subgroup.pow_mem _ (rademacherChar_mem_dualAnnihilatorSubgroup_succ p n) _⟩
  let φ : Multiplicative (ZMod p) →*
      (dualAnnihilatorSubgroup p (n + 1) ⧸
        (dualAnnihilatorSubgroup p n).comap (dualAnnihilatorSubgroup p (n + 1)).subtype) :=
    { toFun := fun a ↦ QuotientGroup.mk (elem a)
      map_one' := by
        have he1 : elem 1 = 1 := Subtype.ext (by simp [elem])
        rw [he1, QuotientGroup.mk_one]
      map_mul' := fun a b ↦ by
        have hpow_eq : rademacherChar p n ^ (a * b).toAdd.val =
            rademacherChar p n ^ a.toAdd.val * rademacherChar p n ^ b.toAdd.val := by
          have hval : (a * b).toAdd.val = (a.toAdd.val + b.toAdd.val) % p := ZMod.val_add _ _
          have hdiv : a.toAdd.val + b.toAdd.val =
              p * ((a.toAdd.val + b.toAdd.val) / p) + (a.toAdd.val + b.toAdd.val) % p :=
            (Nat.div_add_mod _ p).symm
          rw [hval]
          conv_rhs =>
            rw [← pow_add, hdiv, pow_add, pow_mul, rademacherChar_pow_p, one_pow, one_mul]
        have heab : elem (a * b) = elem a * elem b := Subtype.ext hpow_eq
        rw [heab, QuotientGroup.mk_mul] }
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ ?_, fun q ↦ ?_⟩
    · have hmem := QuotientGroup.eq.mp hab
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv] at hmem
      have h1 : (rademacherChar p n (Multiplicative.ofAdd (basicElem p n)) ^ a.toAdd.val)⁻¹ *
          rademacherChar p n (Multiplicative.ofAdd (basicElem p n)) ^ b.toAdd.val = 1 := by
        have h1' := Circle.coe_eq_one.mp
          (hmem (basicElem p n) (basicElem_mem_filtrationSubgroup p n))
        simpa [elem] using h1'
      rw [inv_mul_eq_one] at h1
      have hrg : rademacherChar p n (Multiplicative.ofAdd (basicElem p n)) = omegaCircle p :=
        Circle.ext (charPair_rademacherChar_basicElem_self p hp n)
      rw [hrg] at h1
      have hfin : (⟨a.toAdd.val, ZMod.val_lt a.toAdd⟩ : Fin p) =
          ⟨b.toAdd.val, ZMod.val_lt b.toAdd⟩ :=
        omegaCircle_pow_injective_fin hp (congr_arg Subtype.val h1)
      exact Multiplicative.toAdd.injective (ZMod.val_injective p (congr_arg Fin.val hfin))
    · obtain ⟨⟨χ, hχ⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨pair, ⟨hψ, ha, rfl⟩, -⟩ :=
        existsUnique_dualAnnihilatorSubgroup_succ_decomp hp n hχ
      refine ⟨Multiplicative.ofAdd (pair.2 : ZMod p), ?_⟩
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
      intro x hx
      simp [elem, toAdd_ofAdd, ZMod.val_natCast_of_lt ha, hψ x hx]
  exact MulEquiv.ofBijective φ hbij

/-- Each quotient `G_{n+1}^\bot / G_n^\bot` has cardinality `p` when `1 < p`. -/
theorem natCard_dualAnnihilatorSubgroup_quot {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ) :
    Nat.card (dualAnnihilatorSubgroup p (n + 1) ⧸
      (dualAnnihilatorSubgroup p n).comap (dualAnnihilatorSubgroup p (n + 1)).subtype) = p := by
  rw [← Nat.card_congr (dualAnnihilatorQuotEquiv p hp n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### Dual Dilation Automorphism $\chi \mapsto \chi\mathcal{A}$ -/

/-- Continuous multiplicative endomorphism induced by the forward dilation $\mathcal{A}$ on
`Multiplicative (VilenkinGroup p)`. -/
noncomputable def dilateMulHom (p : ℕ) :
    Multiplicative (VilenkinGroup p) →ₜ* Multiplicative (VilenkinGroup p) where
  toFun x := Multiplicative.ofAdd (dilate p x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [ofAdd_add]
  continuous_toFun := map_continuous (dilate p)

/-- Continuous multiplicative endomorphism induced by the inverse dilation $\mathcal{A}^{-1}$ on
`Multiplicative (VilenkinGroup p)`. -/
noncomputable def dilateSymmMulHom (p : ℕ) :
    Multiplicative (VilenkinGroup p) →ₜ* Multiplicative (VilenkinGroup p) where
  toFun x := Multiplicative.ofAdd ((dilate p).symm x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [ofAdd_add]
  continuous_toFun := map_continuous (dilate p).symm

/-- The dual dilation topological group automorphism $\chi \mapsto \chi\mathcal{A}$, defined by
$(\chi\mathcal{A}, x) = (\chi, \mathcal{A}x)$. -/
noncomputable def dilateDual (p : ℕ) : VilenkinDual p ≃ₜ* VilenkinDual p where
  toEquiv :=
    { toFun := PontryaginDual.map (dilateMulHom p)
      invFun := PontryaginDual.map (dilateSymmMulHom p)
      left_inv := fun χ ↦ PontryaginDual.ext fun x ↦ by
        change χ (Multiplicative.ofAdd (dilate p ((dilate p).symm x.toAdd))) = χ x
        rw [(dilate p).apply_symm_apply]
        rfl
      right_inv := fun χ ↦ PontryaginDual.ext fun x ↦ by
        change χ (Multiplicative.ofAdd ((dilate p).symm (dilate p x.toAdd))) = χ x
        rw [(dilate p).symm_apply_apply]
        rfl }
  map_mul' := map_mul _
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

@[simp]
theorem charPair_dilateDual (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p (dilateDual p χ) x = charPair p χ (dilate p x) :=
  rfl

@[simp]
theorem charPair_dilateDual_symm (p : ℕ) (χ : VilenkinDual p) (x : VilenkinGroup p) :
    charPair p ((dilateDual p).symm χ) x = charPair p χ ((dilate p).symm x) :=
  rfl

/-- Dual dilation shifts Rademacher characters upward: `r_n 𝒜 = r_{n+1}`. -/
theorem dilateDual_rademacherChar (p : ℕ) [NeZero p] (n : ℤ) :
    dilateDual p (rademacherChar p n) = rademacherChar p (n + 1) :=
  PontryaginDual.ext fun _ ↦ rfl

/-- Inverse dual dilation shifts Rademacher characters downward: `r_n 𝒜⁻¹ = r_{n-1}`. -/
theorem dilateDual_symm_rademacherChar (p : ℕ) [NeZero p] (n : ℤ) :
    (dilateDual p).symm (rademacherChar p n) = rademacherChar p (n - 1) :=
  PontryaginDual.ext fun _ ↦ rfl

/-- Dual dilation maps `G_n^\bot` onto `G_{n+1}^\bot`. -/
theorem image_dilateDual_dualAnnihilatorSubgroup (p : ℕ) (n : ℤ) :
    dilateDual p '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      dualAnnihilatorSubgroup p (n + 1) := by
  ext ψ
  simp only [Set.mem_image, SetLike.mem_coe, mem_dualAnnihilatorSubgroup_iff]
  refine ⟨?_, fun hψ ↦ ⟨(dilateDual p).symm ψ, fun x hx ↦ ?_, (dilateDual p).apply_symm_apply ψ⟩⟩
  · rintro ⟨χ, hχ, rfl⟩ x hx
    rw [charPair_dilateDual]
    exact hχ (dilate p x) fun k hk ↦ hx (k + 1) (by linarith)
  · rw [charPair_dilateDual_symm]
    exact hψ ((dilate p).symm x) fun k hk ↦ hx (k - 1) (by linarith)

/-- Inverse dual dilation maps `G_n^\bot` onto `G_{n-1}^\bot`. -/
theorem image_dilateDual_symm_dualAnnihilatorSubgroup (p : ℕ) (n : ℤ) :
    (dilateDual p).symm '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      dualAnnihilatorSubgroup p (n - 1) := by
  ext ψ
  simp only [Set.mem_image, SetLike.mem_coe, mem_dualAnnihilatorSubgroup_iff]
  refine ⟨?_, fun hψ ↦ ⟨dilateDual p ψ, fun x hx ↦ ?_, (dilateDual p).symm_apply_apply ψ⟩⟩
  · rintro ⟨χ, hχ, rfl⟩ x hx
    rw [charPair_dilateDual_symm]
    exact hχ ((dilate p).symm x) fun k hk ↦ hx (k - 1) (by linarith)
  · rw [charPair_dilateDual]
    exact hψ (dilate p x) fun k hk ↦ hx (k + 1) (by linarith)

end Papers.arxiv_2608_16516
