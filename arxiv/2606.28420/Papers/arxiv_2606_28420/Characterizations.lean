module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28420.StrongSemigroup
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import PaperLib.Algebra.AffineMonoid.Face
import PaperLib.NumberTheory.NumericalSemigroup.IntSubsemigroup
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Characterizations of Strong Affine Semigroups

This module formalizes Section 3 of *A note on strong affine semigroups*
(`arXiv:2606.28420`), establishing:

1. The non-parallel-difference characterization of strong affine semigroups (Lemma, lines 117–119).
2. The primitive-ray and numerical-semigroup isomorphism $S \cap \tau \simeq+ \{k \mid kn \in S\}$
   for rays meeting $\mathcal{C}(S)$ nontrivially (line 121), plus inheritance of the strong
   property by face submonoids $S \cap \sigma$ and supporting-hyperplane faces of $\mathcal{C}(S)$
   (Lemma, lines 129–139).
3. The Apéry-set characterization $\mathrm{Ap}(S, E) = A \sqcup B \sqcup \{0\}$ with
   $B \subseteq 2A$ (Lemma `\ref{lemaAperys}`, lines 143–156, together with its sharp equivalence
   requiring unique $\mathrm{msg}(S)$-expressions on $\mathrm{Ap}(S, E)$) and unique
   minimal-generator representation on $\mathrm{Ap}(S, E)$ (Corollary `\ref{escritura_unica}`,
   lines 158–164).
4. The generator-level criterion for strong affine semigroups via $a_1 + a_2 - e_1 \in S$ and
   $3a_1 - e_2 \in S$ (Proposition `\ref{CheckStrongByGenerators}`, lines 168–183).

## Source correspondence

- `Strong_arXiv.tex`, Section 3, lines 114–184.

## Formalization Notes

- Lemma `\ref{lemaAperys}` (lines 143–156): the forward direction holds unconditionally
  (`apSet_multSet_eq_of_isStrong`), whereas the converse fails in general (e.g.
  $S = \langle 5, 6, 9 \rangle \subseteq \mathbb{N}$ has $\mathrm{Ap}(S, 5) = \{0, 6, 9, 12, 18\}$
  with $A = \{6, 9\}$ and $B = \{12, 18\} \subseteq 2A$, yet $6 + 9 - 5 = 10 \notin S$). Adjoining
  unique $\mathrm{msg}(S)$-expression on $\mathrm{Ap}(S, E)$ yields the sharp equivalence
  `isStrong_iff_apSet_multSet_and_unique_expr`.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function PointedCone

/-! ### Non-Parallel Difference Characterization -/

section NonParallelDiff

theorem isStrong_iff_forall_ne_add_nsmul {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    IsStrong S ↔
      ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 →
        (∀ m ∈ multSet S, ∀ k : ℕ, x ≠ y + k • m) →
        ∃ e ∈ multSet S, leMonoid S e (x + y) := by
  rw [isStrong_iff]
  constructor
  · intro hstrong x hx hx0 y hy hy0 hdiff
    obtain ⟨m₀, hm₀, _⟩ := exists_mult_le_of_mem hx hx0
    have hxy : x ≠ y := fun hxy ↦ hdiff m₀ hm₀ 0 (by simpa using hxy)
    exact hstrong x hx hx0 y hy hy0 hxy
  · intro h x hx hx0 y hy hy0 hxy
    by_cases hdiff : ∀ m ∈ multSet S, ∀ k : ℕ, x ≠ y + k • m
    · exact h x hx hx0 y hy hy0 hdiff
    · push Not at hdiff
      obtain ⟨m, hm, k, rfl⟩ := hdiff
      have hk0 : k ≠ 0 := fun hk0 ↦ hxy (by simp [hk0])
      refine ⟨m, hm, leMonoid_iff.mpr ⟨2 • y + (k - 1) • m, ?_, ?_⟩⟩
      · exact S.add_mem (S.nsmul_mem hy 2) (S.nsmul_mem (multSet_subset S hm) (k - 1))
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        calc
          m + (2 • y + (k - 1) • m) = 2 • y + (1 • m + (k - 1) • m) := by
            rw [one_smul]; abel
          _ = 2 • y + k • m := by rw [← add_nsmul, Nat.add_sub_of_le hk1]
          _ = y + k • m + y := by rw [two_nsmul]; abel

theorem isStrong_iff_forall_int_sub_ne_nsmul {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    IsStrong S ↔
      ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 →
        (∀ m ∈ multSet S, ∀ k : ℕ, natToInt p x - natToInt p y ≠ (k : ℤ) • natToInt p m) →
        ∃ e ∈ multSet S, leMonoid S e (x + y) := by
  rw [isStrong_iff_forall_ne_add_nsmul]
  refine forall₅_congr fun x _ _ y _ ↦ ?_
  have hiff : (∀ m ∈ multSet S, ∀ k : ℕ, x ≠ y + k • m) ↔
      (∀ m ∈ multSet S, ∀ k : ℕ, natToInt p x - natToInt p y ≠ (k : ℤ) • natToInt p m) := by
    refine forall₂_congr fun m _ ↦ forall_congr' fun k ↦ not_congr ?_
    constructor
    · rintro rfl
      rw [map_add, map_nsmul, natCast_zsmul, add_sub_cancel_left]
    · intro h
      apply natToInt_injective p
      rw [map_add, map_nsmul, ← natCast_zsmul]
      exact (sub_eq_iff_eq_add'.mp h).symm ▸ (by rw [add_comm])
  exact forall_congr' fun _ ↦ imp_congr_left hiff

end NonParallelDiff

/-! ### Inheritance on Faces of the Spanning Cone -/

section FaceInheritance

/-- The submonoid $S \cap \sigma$ of an additive submonoid $S \le \mathbb{N}^p$ cut out by a cone
`F : PointedCone ℚ (Fin p → ℚ)`. -/
noncomputable def faceSubmonoid {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (F : PointedCone ℚ (Fin p → ℚ)) : AddSubmonoid (Fin p → ℕ) :=
  S ⊓ F.latticePoints (natToRat p)

theorem faceSubmonoid_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (F : PointedCone ℚ (Fin p → ℚ)) :
    faceSubmonoid S F = S ⊓ F.latticePoints (natToRat p) := by rw [faceSubmonoid]

lemma mem_faceSubmonoid_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {F : PointedCone ℚ (Fin p → ℚ)} {x : Fin p → ℕ} :
    x ∈ faceSubmonoid S F ↔ x ∈ S ∧ natToRat p x ∈ F := by
  rw [faceSubmonoid_def, AddSubmonoid.mem_inf, PointedCone.mem_latticePoints]

theorem faceSubmonoid_le {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    (F : PointedCone ℚ (Fin p → ℚ)) : faceSubmonoid S F ≤ S := by
  rw [faceSubmonoid_def]
  exact inf_le_left

private lemma addSaturated_comap_faceSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {F : PointedCone ℚ (Fin p → ℚ)} (hF : F.IsFaceOf (ratCone (S : Set (Fin p → ℕ)))) :
    ((faceSubmonoid S F).comap S.subtype).AddSaturated := by
  intro ⟨x, hxS⟩ ⟨y, hyS⟩ hxy
  rw [AddSubmonoid.mem_comap, mem_faceSubmonoid_iff] at hxy
  change x + y ∈ S ∧ natToRat p (x + y) ∈ F at hxy
  rw [map_add] at hxy
  have hxC : natToRat p x ∈ ratCone (S : Set (Fin p → ℕ)) :=
    mem_intCone_iff_mem_ratCone.mp (subset_intCone hxS)
  have hyC : natToRat p y ∈ ratCone (S : Set (Fin p → ℕ)) :=
    mem_intCone_iff_mem_ratCone.mp (subset_intCone hyS)
  refine ⟨?_, ?_⟩
  · rw [AddSubmonoid.mem_comap, mem_faceSubmonoid_iff]
    exact ⟨hxS, hF.mem_of_add_mem_left hxC hyC hxy.2⟩
  · rw [AddSubmonoid.mem_comap, mem_faceSubmonoid_iff]
    exact ⟨hyS, hF.mem_of_add_mem_right hxC hyC hxy.2⟩

theorem fg_faceSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {F : PointedCone ℚ (Fin p → ℚ)} (hF : F.IsFaceOf (ratCone (S : Set (Fin p → ℕ)))) :
    (faceSubmonoid S F).FG := by
  have _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hS
  have hcomap_fg : ((faceSubmonoid S F).comap S.subtype).FG :=
    (addSaturated_comap_faceSubmonoid hF).fg_of_fg
  have hmap_eq : ((faceSubmonoid S F).comap S.subtype).map S.subtype = faceSubmonoid S F := by
    ext x
    simp only [AddSubmonoid.mem_map, AddSubmonoid.mem_comap, AddSubmonoid.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, faceSubmonoid_le S F hx⟩, hx, rfl⟩⟩
  rw [← hmap_eq]
  exact hcomap_fg.map S.subtype

private lemma ratCone_eq_hull_msg {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    ratCone (S : Set (Fin p → ℕ)) =
      PointedCone.hull ℚ (natToRat p '' (msg S hS : Set (Fin p → ℕ))) := by
  have hcone := intCone_fg_eq_intCone_msgSet hS
  have h1 : ratCone (S : Set (Fin p → ℕ)) = ratCone (msgSet S) := by
    refine le_antisymm ?_ (ratCone_mono (msgSet_subset S))
    rw [ratCone_def, PointedCone.hull, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have hs_int : s ∈ intCone (msgSet S) := hcone ▸ subset_intCone hs
    exact mem_intCone_iff_mem_ratCone.mp hs_int
  rw [h1, coe_msg, ratCone_def]

theorem ratCone_faceSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {F : PointedCone ℚ (Fin p → ℚ)} (hF : F.IsFaceOf (ratCone (S : Set (Fin p → ℕ)))) :
    ratCone (faceSubmonoid S F : Set (Fin p → ℕ)) = F := by
  have hC_eq := ratCone_eq_hull_msg hS
  refine le_antisymm ?_ ?_
  · rw [ratCone_def, PointedCone.hull, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact (mem_faceSubmonoid_iff.mp hx).2
  · have hF_eq : F = PointedCone.hull ℚ
        ((natToRat p '' (msg S hS : Set (Fin p → ℕ))) ∩ (F : Set (Fin p → ℚ))) :=
      hF.eq_hull_inter_of_eq_hull hC_eq
    refine le_trans hF_eq.le ?_
    rw [ratCone_def, PointedCone.hull, PointedCone.hull]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨g, hg, rfl⟩, hgF⟩
    refine ⟨g, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_faceSubmonoid_iff]
    exact ⟨msgSet_subset S ((mem_msg_iff hS).mp hg), hgF⟩

theorem multSet_faceSubmonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {F : PointedCone ℚ (Fin p → ℚ)} (hF : F.IsFaceOf (ratCone (S : Set (Fin p → ℕ)))) :
    multSet (faceSubmonoid S F) = multSet S ∩ (F.latticePoints (natToRat p) : Set (Fin p → ℕ)) := by
  ext e
  rw [Set.mem_inter_iff, SetLike.mem_coe, PointedCone.mem_latticePoints, mem_multSet_iff,
    mem_multSet_iff, mem_faceSubmonoid_iff]
  constructor
  · rintro ⟨⟨heS, heF⟩, he0, hmin⟩
    refine ⟨⟨heS, he0, fun y hyS hy0 hye ↦ ?_⟩, heF⟩
    obtain ⟨c, hc_cone, hce⟩ := leMonoid_iff.mp hye
    have hc_rat : natToRat p c ∈ ratCone (S : Set (Fin p → ℕ)) :=
      mem_intCone_iff_mem_ratCone.mp hc_cone
    have hy_rat : natToRat p y ∈ ratCone (S : Set (Fin p → ℕ)) :=
      mem_intCone_iff_mem_ratCone.mp (subset_intCone hyS)
    have hsum : natToRat p y + natToRat p c = natToRat p e := by rw [← map_add, hce]
    have hyF : natToRat p y ∈ F := hF.mem_of_add_mem_left hy_rat hc_rat (hsum ▸ heF)
    have hcF : natToRat p c ∈ F := hF.mem_of_add_mem_right hy_rat hc_rat (hsum ▸ heF)
    have hc_face : c ∈ intCone (faceSubmonoid S F : Set (Fin p → ℕ)) := by
      rw [mem_intCone_iff_mem_ratCone, ratCone_faceSubmonoid hS hF]
      exact hcF
    exact hmin y (mem_faceSubmonoid_iff.mpr ⟨hyS, hyF⟩) hy0 (leMonoid_iff.mpr ⟨c, hc_face, hce⟩)
  · rintro ⟨⟨heS, he0, hmin⟩, heF⟩
    refine ⟨⟨heS, heF⟩, he0, fun y hy hy0 hye ↦ ?_⟩
    have hcone_le : intCone (faceSubmonoid S F : Set (Fin p → ℕ)) ≤ intCone (S : Set (Fin p → ℕ)) :=
      intCone_mono (SetLike.coe_subset_coe.mpr (faceSubmonoid_le S F))
    exact hmin y (faceSubmonoid_le S F hy) hy0 (leMonoid_mono hcone_le hye)

theorem faceSubmonoid_isStrong {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {F : PointedCone ℚ (Fin p → ℚ)}
    (hF : F.IsFaceOf (ratCone (S : Set (Fin p → ℕ)))) :
    IsStrong (faceSubmonoid S F) := by
  have hC_fg : (ratCone (S : Set (Fin p → ℕ))).FG := by
    rw [ratCone_eq_hull_msg hS]
    exact ⟨(msg S hS).image (natToRat p), by simp⟩
  obtain ⟨φ, hφ_nn, hφ_zero⟩ := hF.exists_nonneg_linear_zero_iff hC_fg
  rw [isStrong_iff] at hstrong ⊢
  intro x hx hx0 y hy hy0 hxy
  obtain ⟨hxS, hxF⟩ := mem_faceSubmonoid_iff.mp hx
  obtain ⟨hyS, hyF⟩ := mem_faceSubmonoid_iff.mp hy
  obtain ⟨e, he_mult, hex⟩ := hstrong x hxS hx0 y hyS hy0 hxy
  obtain ⟨s, hsS, hse⟩ := leMonoid_iff.mp hex
  have heC : natToRat p e ∈ ratCone (S : Set (Fin p → ℕ)) :=
    mem_intCone_iff_mem_ratCone.mp (subset_intCone (multSet_subset S he_mult))
  have hsC : natToRat p s ∈ ratCone (S : Set (Fin p → ℕ)) :=
    mem_intCone_iff_mem_ratCone.mp (subset_intCone hsS)
  have hx0_val : φ (natToRat p x) = 0 :=
    (hφ_zero _ (mem_intCone_iff_mem_ratCone.mp (subset_intCone hxS))).mpr hxF
  have hy0_val : φ (natToRat p y) = 0 :=
    (hφ_zero _ (mem_intCone_iff_mem_ratCone.mp (subset_intCone hyS))).mpr hyF
  have hφ_sum : φ (natToRat p e) + φ (natToRat p s) = 0 := by
    calc
      φ (natToRat p e) + φ (natToRat p s) = φ (natToRat p (e + s)) := by
        rw [map_add, map_add]
      _ = φ (natToRat p (x + y)) := by rw [hse]
      _ = φ (natToRat p x) + φ (natToRat p y) := by rw [map_add, map_add]
      _ = 0 := by rw [hx0_val, hy0_val, add_zero]
  have he_zero : φ (natToRat p e) = 0 :=
    (add_eq_zero_iff_of_nonneg (hφ_nn _ heC) (hφ_nn _ hsC)).mp hφ_sum |>.1
  have hs_zero : φ (natToRat p s) = 0 :=
    (add_eq_zero_iff_of_nonneg (hφ_nn _ heC) (hφ_nn _ hsC)).mp hφ_sum |>.2
  have heF : natToRat p e ∈ F := (hφ_zero _ heC).mp he_zero
  have hsF : natToRat p s ∈ F := (hφ_zero _ hsC).mp hs_zero
  have he_face : e ∈ multSet (faceSubmonoid S F) := by
    rw [multSet_faceSubmonoid hS hF]
    exact ⟨he_mult, PointedCone.mem_latticePoints.mpr heF⟩
  exact ⟨e, he_face, leMonoid_iff.mpr ⟨s, mem_faceSubmonoid_iff.mpr ⟨hsS, hsF⟩, hse⟩⟩

theorem kerHyperplaneSubmonoid_isStrong {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) (φ : Module.Dual ℚ (Fin p → ℚ))
    (hφ : ∀ z ∈ ratCone (S : Set (Fin p → ℕ)), 0 ≤ φ z) :
    IsStrong (faceSubmonoid S (ratCone (S : Set (Fin p → ℕ)) ⊓
      PointedCone.ofSubmodule (LinearMap.ker φ))) :=
  faceSubmonoid_isStrong hS hstrong (PointedCone.isFaceOf_inf_ker hφ)

/-- The submonoid `{k : ℕ | k • n ∈ S}` corresponding to `S ∩ τ` along `τ ∩ ℕ^p = ⟨n⟩`
(`Strong_arXiv.tex`, line 121). -/
def raySubmonoid {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) : AddSubmonoid ℕ where
  carrier := {k : ℕ | k • n ∈ S}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b) • n ∈ S
    rw [add_nsmul]
    exact S.add_mem ha hb

theorem raySubmonoid_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (n : Fin p → ℕ) :
    (raySubmonoid S n : Set ℕ) = {k : ℕ | k • n ∈ S} := by
  rw [raySubmonoid]; rfl

@[simp]
lemma mem_raySubmonoid_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {n : Fin p → ℕ} {k : ℕ} :
    k ∈ raySubmonoid S n ↔ k • n ∈ S := by
  rw [← SetLike.mem_coe, raySubmonoid_def, Set.mem_ofPred_eq]

private lemma nsmul_inj_of_ne_zero_char {p : ℕ} {n : Fin p → ℕ} (hn : n ≠ 0) :
    Injective (fun k : ℕ ↦ k • n) := fun _ _ h ↦
  Nat.mul_right_cancel (coordSum_pos_iff.mpr hn)
    (by simpa only [coordSum_nsmul] using congrArg coordSum h)

private lemma hull_singleton_smul_pos {p : ℕ} {v : Fin p → ℚ} {q : ℚ} (hq : 0 < q) :
    (ℚ ∙₊ (q • v)) = (ℚ ∙₊ v) := by
  refine le_antisymm ?_ ?_
  · rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]
    exact (ℚ ∙₊ v).smul_mem hq.le (PointedCone.subset_hull rfl)
  · rw [PointedCone.hull, Submodule.span_le, Set.singleton_subset_iff]
    have hq' : (0 : ℚ) ≤ q⁻¹ := inv_nonneg.mpr hq.le
    simpa [smul_smul, inv_mul_cancel₀ hq.ne', one_smul] using
      (ℚ ∙₊ (q • v)).smul_mem hq' (PointedCone.subset_hull rfl)

/-- Explicit additive equivalence `faceSubmonoid S τ ≃+ raySubmonoid S n` whenever `n ≠ 0` is the
primitive lattice generator of `τ` (`Strong_arXiv.tex`, line 121). -/
noncomputable def faceSubmonoidRayEquiv {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {τ : PointedCone ℚ (Fin p → ℚ)} {n : Fin p → ℕ}
    (hn0 : n ≠ 0) (hgen : ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n) :
    faceSubmonoid S τ ≃+ raySubmonoid S n :=
  { toFun := fun x ↦ by
      classical
      exact ⟨Classical.choose ((hgen x.1).mp (mem_faceSubmonoid_iff.mp x.2).2), by
        have hspec := Classical.choose_spec ((hgen x.1).mp (mem_faceSubmonoid_iff.mp x.2).2)
        rw [mem_raySubmonoid_iff, ← hspec]
        exact (mem_faceSubmonoid_iff.mp x.2).1⟩
    invFun := fun k ↦
      ⟨k.1 • n, mem_faceSubmonoid_iff.mpr ⟨mem_raySubmonoid_iff.mp k.2, (hgen _).mpr ⟨k.1, rfl⟩⟩⟩
    left_inv := fun x ↦ Subtype.ext <| by
      classical
      exact (Classical.choose_spec ((hgen x.1).mp (mem_faceSubmonoid_iff.mp x.2).2)).symm
    right_inv := fun k ↦ Subtype.ext <| nsmul_inj_of_ne_zero_char hn0 <| by
      classical
      exact (Classical.choose_spec ((hgen (k.1 • n)).mp ((hgen _).mpr ⟨k.1, rfl⟩))).symm
    map_add' := fun x y ↦ Subtype.ext <| nsmul_inj_of_ne_zero_char hn0 <| by
      classical
      have hx := Classical.choose_spec ((hgen x.1).mp (mem_faceSubmonoid_iff.mp x.2).2)
      have hy := Classical.choose_spec ((hgen y.1).mp (mem_faceSubmonoid_iff.mp y.2).2)
      have hxy := Classical.choose_spec
        ((hgen (x + y).1).mp (mem_faceSubmonoid_iff.mp (x + y).2).2)
      change Classical.choose _ • n = (Classical.choose _ + Classical.choose _) • n
      rw [← hxy, add_nsmul, ← hx, ← hy]
      rfl }

@[simp]
lemma faceSubmonoidRayEquiv_symm_apply {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {τ : PointedCone ℚ (Fin p → ℚ)} {n : Fin p → ℕ}
    (hn0 : n ≠ 0) (hgen : ∀ x : Fin p → ℕ, natToRat p x ∈ τ ↔ ∃ k : ℕ, x = k • n)
    (k : raySubmonoid S n) :
    ((faceSubmonoidRayEquiv S hn0 hgen).symm k).1 = k.1 • n := by
  rw [faceSubmonoidRayEquiv]
  rfl

/-- Primitive lattice generator and additive isomorphism `S ∩ τ ≃+ {k : ℕ | k • n ∈ S}` for
any 1-dimensional ray `τ = ℚ ∙₊ v` with `{0} ⊂neq τ ∩ C(S)` (`Strong_arXiv.tex`, line 121). -/
theorem exists_primitiveRayGen_and_equiv_of_ray {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {v : Fin p → ℚ}
    (hnontriv : ∃ x ∈ intCone (S : Set (Fin p → ℕ)), x ≠ 0 ∧ natToRat p x ∈ (ℚ ∙₊ v)) :
    ∃ n : Fin p → ℕ, n ≠ 0 ∧
      (∀ x : Fin p → ℕ, natToRat p x ∈ (ℚ ∙₊ v) ↔ ∃ k : ℕ, x = k • n) ∧
      Nonempty (faceSubmonoid S (ℚ ∙₊ v) ≃+ raySubmonoid S n) := by
  classical
  obtain ⟨x₀, _, hx₀0, hx₀_ray⟩ := hnontriv
  let d : ℕ := Finset.univ.gcd x₀
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hx₀0 (funext fun i ↦
    (Finset.gcd_eq_zero_iff.mp hd0) i (Finset.mem_univ i))
  let n : Fin p → ℕ := fun i ↦ x₀ i / d
  have hdn : d • n = x₀ := funext fun i ↦ Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hray_eq : (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p n) := by
    obtain ⟨q, hq0, hqx⟩ := PointedCone.mem_hull_singleton.mp hx₀_ray
    have hqpos : 0 < q := lt_of_le_of_ne hq0 fun h0 ↦
      hx₀0 (natToRat_injective p (by simpa [← h0, map_zero] using hqx.symm))
    have h1 : (ℚ ∙₊ v) = (ℚ ∙₊ natToRat p x₀) := by
      rw [← hqx, hull_singleton_smul_pos hqpos]
    rw [h1, ← hdn, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    exact hull_singleton_smul_pos (Nat.cast_pos.mpr hd_pos)
  have hn0 : n ≠ 0 := fun h ↦ hx₀0 (by rw [← hdn, h, smul_zero])
  have hgen : ∀ x : Fin p → ℕ, natToRat p x ∈ (ℚ ∙₊ v) ↔ ∃ k : ℕ, x = k • n := by
    intro x
    rw [hray_eq]
    constructor
    · intro hx
      obtain ⟨q, hq0, hqx⟩ := PointedCone.mem_hull_singleton.mp hx
      let k := q.num.toNat; let b := q.den
      have hk_eq : (k : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
      have hcop : k.Coprime b := (show k = q.num.natAbs by simpa using congrArg Int.natAbs hk_eq) ▸
        q.reduced
      have hbq : (b : ℚ) * q = (k : ℚ) := by
        rw [mul_comm, Rat.mul_den_eq_num]; exact_mod_cast hk_eq.symm
      have hmul : ∀ i : Fin p, b * x i = k * n i := fun i ↦ Nat.cast_injective (R := ℚ) (by
        have hi := congrFun hqx i; simp only [Pi.smul_apply, smul_eq_mul, natToRat_apply] at hi
        push_cast; rw [← hi, ← mul_assoc, hbq])
      have hb1 : b = 1 := Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left hd_pos).mp (by
        simpa using Finset.dvd_gcd fun i _ ↦ hdn ▸ Nat.mul_dvd_mul_left d
          (hcop.symm.dvd_of_dvd_mul_left ⟨x i, (hmul i).symm⟩)))
      exact ⟨k, funext fun i ↦ by simpa [hb1] using hmul i⟩
    · rintro ⟨k, rfl⟩
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      exact PointedCone.mem_hull_singleton.mpr ⟨k, Nat.cast_nonneg k, rfl⟩
  exact ⟨n, hn0, hgen, ⟨faceSubmonoidRayEquiv S hn0 hgen⟩⟩

/-- Every nontrivial submonoid `M ≤ ℕ` (i.e. containing some `a > 0`) is additively isomorphic
via division by `d = Nat.setGcd M` to the numerical semigroup `{k : ℕ | d * k ∈ M}`. -/
theorem exists_isNumericalSemigroup_equiv_of_exists_pos (M : AddSubmonoid ℕ)
    (hpos : ∃ a ∈ M, 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∃ N : AddSubmonoid ℕ, N.IsNumericalSemigroup ∧
      (∀ k : ℕ, k ∈ N ↔ d * k ∈ M) ∧ Nonempty (M ≃+ N) := by
  let d := Nat.setGcd (M : Set ℕ)
  have hd_pos : 0 < d := AddSubsemigroup.nat_setGcd_pos_of_exists_pos
    (A := M.toAddSubsemigroup) hpos
  let N : AddSubmonoid ℕ :=
    { carrier := {k : ℕ | d * k ∈ M}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change d * (a + b) ∈ M
        rw [mul_add]
        exact M.add_mem ha hb }
  have hN_fin : (N : Set ℕ)ᶜ.Finite := by
    have hfin_M := AddSubsemigroup.finite_range_nat_setGcd_mul_sdiff M.toAddSubsemigroup
    have hinj : Injective (fun k : ℕ ↦ d * k) := fun _ _ h ↦ Nat.mul_left_cancel hd_pos h
    refine (hfin_M.preimage hinj.injOn).subset fun k hk ↦ ?_
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_range, SetLike.mem_coe]
    exact ⟨⟨k, rfl⟩, hk⟩
  have hN_num : N.IsNumericalSemigroup := (AddSubmonoid.isNumericalSemigroup_def N).mpr hN_fin
  let toFun : M → N := fun m ↦ ⟨m.1 / d, by
    change d * (m.1 / d) ∈ M
    rw [Nat.mul_div_cancel' (Nat.setGcd_dvd_of_mem m.2)]
    exact m.2⟩
  let invFun : N → M := fun k ↦ ⟨d * k.1, k.2⟩
  let eqv : M ≃+ N :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun m ↦ Subtype.ext (Nat.mul_div_cancel' (Nat.setGcd_dvd_of_mem m.2))
      right_inv := fun k ↦ Subtype.ext (Nat.mul_div_cancel_left k.1 hd_pos)
      map_add' := fun a b ↦ Subtype.ext <| by
        change (a.1 + b.1) / d = a.1 / d + b.1 / d
        exact Nat.mul_left_cancel hd_pos (by
          rw [mul_add, Nat.mul_div_cancel' (Nat.setGcd_dvd_of_mem (M.add_mem a.2 b.2)),
            Nat.mul_div_cancel' (Nat.setGcd_dvd_of_mem a.2),
            Nat.mul_div_cancel' (Nat.setGcd_dvd_of_mem b.2)]) }
  exact ⟨d, hd_pos, N, hN_num, fun _ ↦ Iff.rfl, ⟨eqv⟩⟩

/-- Combined ray isomorphism (`Strong_arXiv.tex`, line 121): for any submonoid `S ≤ ℕ^p` and ray
`τ = ℚ ∙₊ v` meeting `C(S)` nontrivially (`{0} ⊂neq τ ∩ C(S)`), `τ ∩ ℕ^p = ⟨n⟩` for a primitive
`n ≠ 0`, `S ∩ τ ≃+ {k : ℕ | k • n ∈ S}`, and `S ∩ τ` is additively isomorphic to a numerical
semigroup (`AddSubmonoid.IsNumericalSemigroup`). -/
theorem ray_isNumericalSemigroup_equiv {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {v : Fin p → ℚ}
    (hnontriv : ∃ x ∈ intCone (S : Set (Fin p → ℕ)), x ≠ 0 ∧ natToRat p x ∈ (ℚ ∙₊ v)) :
    ∃ n : Fin p → ℕ, n ≠ 0 ∧
      (∀ x : Fin p → ℕ, natToRat p x ∈ (ℚ ∙₊ v) ↔ ∃ k : ℕ, x = k • n) ∧
      Nonempty (faceSubmonoid S (ℚ ∙₊ v) ≃+ raySubmonoid S n) ∧
        ∃ N : AddSubmonoid ℕ, N.IsNumericalSemigroup ∧
          Nonempty (faceSubmonoid S (ℚ ∙₊ v) ≃+ N) := by
  obtain ⟨x, hx_cone, hx0, hx_ray⟩ := hnontriv
  obtain ⟨n, hn0, hgen, ⟨eqv₁⟩⟩ :=
    exists_primitiveRayGen_and_equiv_of_ray S ⟨x, hx_cone, hx0, hx_ray⟩
  obtain ⟨M, hM_pos, hMx⟩ := mem_intCone_iff_exists_pos_nsmul.mp hx_cone
  have hMx_mem : M • x ∈ S := (AddSubmonoid.closure_le.mpr subset_rfl) hMx
  obtain ⟨k, hk⟩ := (hgen (M • x)).mp (by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    exact (ℚ ∙₊ v).smul_mem (Nat.cast_nonneg M) hx_ray)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    have hzero : M • x = 0 := by simpa [hk0] using hk
    exact (Nat.mul_pos hM_pos (coordSum_pos_iff.mpr hx0)).ne' (by
      simpa only [coordSum_nsmul, coordSum_zero] using congrArg coordSum hzero)
  have hk_mem : k ∈ raySubmonoid S n := by
    rw [mem_raySubmonoid_iff, ← hk]
    exact hMx_mem
  obtain ⟨d, _, N, hN_num, _, ⟨eqv₂⟩⟩ :=
    exists_isNumericalSemigroup_equiv_of_exists_pos (raySubmonoid S n) ⟨k, hk_mem, hk_pos⟩
  exact ⟨n, hn0, hgen, ⟨eqv₁⟩, N, hN_num, ⟨eqv₁.trans eqv₂⟩⟩

end FaceInheritance

/-! ### Apéry Set Characterization and Unique Representation -/

section AperyCharacterization

/-- Unique representation of an element `x` in terms of the finite minimal generating set
`msg S hS`. -/
def HasUniqueMsgExpr {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (x : Fin p → ℕ) : Prop :=
  ∀ c₁ c₂ : msg S hS → ℕ,
    (∑ g : msg S hS, c₁ g • g.1) = x → (∑ g : msg S hS, c₂ g • g.1) = x → c₁ = c₂

theorem hasUniqueMsgExpr_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (x : Fin p → ℕ) :
    HasUniqueMsgExpr S hS x =
      (∀ c₁ c₂ : msg S hS → ℕ,
        (∑ g : msg S hS, c₁ g • g.1) = x → (∑ g : msg S hS, c₂ g • g.1) = x → c₁ = c₂) := by
  rw [HasUniqueMsgExpr]

lemma hasUniqueMsgExpr_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG} {x : Fin p → ℕ} :
    HasUniqueMsgExpr S hS x ↔
      ∀ c₁ c₂ : msg S hS → ℕ,
        (∑ g : msg S hS, c₁ g • g.1) = x → (∑ g : msg S hS, c₂ g • g.1) = x → c₁ = c₂ := by
  rw [hasUniqueMsgExpr_def]

private lemma sum_msg_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (c : msg S hS → ℕ) : (∑ g : msg S hS, c g • g.1) ∈ S :=
  S.sum_mem fun g _ ↦ S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g.2)) _

private lemma sum_msg_eq_zero_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (c : msg S hS → ℕ) : (∑ g : msg S hS, c g • g.1) = 0 ↔ c = 0 := by
  constructor
  · intro h
    ext g
    have h0 : c g • g.1 = 0 :=
      (Finset.sum_eq_zero_iff.mp h g (Finset.mem_univ g))
    have hg0 : g.1 ≠ 0 := (mem_msgSet_iff.mp ((mem_msg_iff hS).mp g.2)).2.1
    by_contra hcg
    exact hg0 (funext fun i ↦ (Nat.mul_eq_zero.mp (congrFun h0 i)).resolve_left hcg)
  · rintro rfl
    simp

private lemma exists_add_decomp_of_two_le_sum {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (c : msg S hS → ℕ) (h2 : 2 ≤ ∑ g : msg S hS, c g) :
    ∃ (g₀ : msg S hS) (v : Fin p → ℕ),
      1 ≤ c g₀ ∧ v ∈ S ∧ v ≠ 0 ∧ g₀.1 + v = ∑ g : msg S hS, c g • g.1 := by
  classical
  have hex : ∃ g₀ : msg S hS, 0 < c g₀ := by
    by_contra hno
    push Not at hno
    have h0 : ∑ g : msg S hS, c g = 0 :=
      Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
    omega
  obtain ⟨g₀, hg₀⟩ := hex
  let c' : msg S hS → ℕ := fun g ↦ if g = g₀ then c g₀ - 1 else c g
  have hsum_c' : ∑ g : msg S hS, c' g = (∑ g : msg S hS, c g) - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ g₀)
    have hsplit' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ g₀)
    have herase : ∑ g ∈ Finset.univ.erase g₀, c' g = ∑ g ∈ Finset.univ.erase g₀, c g := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      simp [c', (Finset.mem_erase.mp hg).1]
    have hg₀' : c' g₀ = c g₀ - 1 := by simp [c']
    omega
  have hc'_ne : c' ≠ 0 := by
    intro h0
    have h0' : ∑ g : msg S hS, c' g = 0 := by simp [h0]
    omega
  refine ⟨g₀, ∑ g : msg S hS, c' g • g.1, hg₀, sum_msg_mem c',
    fun hv0 ↦ hc'_ne ((sum_msg_eq_zero_iff c').mp hv0), ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c g • g.1)
    (Finset.mem_univ g₀)
  have hsplit' := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c' g • g.1)
    (Finset.mem_univ g₀)
  have herase : ∑ g ∈ Finset.univ.erase g₀, c' g • g.1 =
      ∑ g ∈ Finset.univ.erase g₀, c g • g.1 := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    simp [c', (Finset.mem_erase.mp hg).1]
  rw [← hsplit, ← hsplit', herase]
  simp only [c', ↓reduceIte]
  have hdecomp : c g₀ • g₀.1 = g₀.1 + (c g₀ - 1) • g₀.1 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsub : 1 + (c g₀ - 1) = c g₀ := Nat.add_sub_of_le hg₀
    calc
      c g₀ * g₀.1 i = (1 + (c g₀ - 1)) * g₀.1 i := by rw [hsub]
      _ = g₀.1 i + (c g₀ - 1) * g₀.1 i := by ring
  rw [hdecomp, add_assoc]

/-- Forward direction of Lemma `\ref{lemaAperys}`: if `S` is strong, then
$\mathrm{Ap}(S, E) = A \sqcup B \sqcup \{0\}$ for some $B \subseteq 2A$. -/
theorem apSet_multSet_eq_of_isStrong {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hstrong : IsStrong S) :
    ∃ B : Set (Fin p → ℕ), B ⊆ (fun a ↦ 2 • a) '' extraGensSet S ∧
      apSet S (multSet S) = extraGensSet S ∪ B ∪ {0} := by
  refine ⟨apSet S (multSet S) ∩ ((fun a ↦ 2 • a) '' extraGensSet S),
    Set.inter_subset_right, ?_⟩
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    by_cases hxA : x ∈ extraGensSet S
    · exact Or.inl (Or.inl hxA)
    refine Or.inl (Or.inr ⟨hx, ?_⟩)
    rw [mem_apSet_iff] at hx
    have hx_not_mult : x ∉ multSet S := fun hm ↦
      hx.2 x hm (leMonoid_refl S x)
    have hx_not_msg : x ∉ msgSet S := fun hm ↦
      hxA (mem_extraGensSet_iff.mpr ⟨hm, hx_not_mult⟩)
    rw [mem_msgSet_iff] at hx_not_msg
    push Not at hx_not_msg
    obtain ⟨s, hsS, hs0, hsx, hs_ne⟩ := hx_not_msg hx.1 hx0
    obtain ⟨s', hs'S, hsum⟩ := leMonoid_iff.mp hsx
    have hs'0 : s' ≠ 0 := fun h0 ↦ hs_ne (by simpa [h0] using hsum)
    have hss' : s = s' := by
      by_contra hne
      obtain ⟨e, he_mult, he_le⟩ := (isStrong_iff.mp hstrong) s hsS hs0 s' hs'S hs'0 hne
      exact hx.2 e he_mult (hsum ▸ he_le)
    subst hss'
    have hx2s : x = 2 • s := by rw [← hsum, two_nsmul]
    have hs_msg : s ∈ msgSet S := by
      rw [mem_msgSet_iff]
      refine ⟨hsS, hs0, fun t htS ht0 hts ↦ ?_⟩
      by_contra hts_ne
      obtain ⟨u, huS, htu⟩ := leMonoid_iff.mp hts
      have hu0 : u ≠ 0 := fun h0 ↦ hts_ne (by simpa [h0] using htu)
      have hdecomp : t + (t + 2 • u) = x := by
        rw [hx2s, ← htu, two_nsmul, two_nsmul]
        abel
      have hne_tu : t ≠ t + 2 • u := fun heq ↦ by
        have h2u : 2 • u = 0 := add_left_cancel (a := t) (by simpa using heq.symm)
        exact hu0 (funext fun i ↦ by
          have hi := congrFun h2u i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          omega)
      have ht2u0 : t + 2 • u ≠ 0 := fun h0 ↦ ht0 (funext fun i ↦ by
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        omega)
      obtain ⟨e, he_mult, he_le⟩ := (isStrong_iff.mp hstrong) t htS ht0 (t + 2 • u)
        (S.add_mem htS (S.nsmul_mem huS 2)) ht2u0 hne_tu
      exact hx.2 e he_mult (hdecomp ▸ he_le)
    have hs_not_mult : s ∉ multSet S := fun hm ↦
      hx.2 s hm (leMonoid_iff.mpr ⟨s, hsS, hsum⟩)
    exact ⟨s, mem_extraGensSet_iff.mpr ⟨hs_msg, hs_not_mult⟩, hx2s.symm⟩
  · rintro ((hxA | ⟨hx, _⟩) | rfl)
    · exact extraGensSet_subset_apSet_multSet S hxA
    · exact hx
    · exact zero_mem_apSet (zero_notMem_multSet S)

/-- Corollary `\ref{escritura_unica}`: when `S` is strong, every element of $\mathrm{Ap}(S, E)$
has a unique expression in terms of $\mathrm{msg}(S)$. -/
theorem unique_msgExpr_of_isStrong_of_mem_apSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) (hstrong : IsStrong S) {x : Fin p → ℕ}
    (hx : x ∈ apSet S (multSet S)) : HasUniqueMsgExpr S hS x := by
  classical
  rw [hasUniqueMsgExpr_iff]
  intro c₁ c₂ hc₁ hc₂
  have hw_eq : ∀ c : msg S hS → ℕ, (∑ g : msg S hS, c g • g.1) = x →
      ∑ g : msg S hS, c g = ∑ g : msg S hS, c₁ g := by
    intro c hc
    have h_le2 : ∀ d : msg S hS → ℕ, (∑ g : msg S hS, d g • g.1) = x →
        ∑ g : msg S hS, d g ≤ 2 := by
      intro d hd
      by_contra h3
      push Not at h3
      obtain ⟨g₀, v, hg₀, hvS, hv0, hsum⟩ := exists_add_decomp_of_two_le_sum d (by omega)
      have hg₀_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₀.2)
      have hg₀_ne_v : g₀.1 ≠ v := by
        intro heq
        have hx2 : 2 • g₀.1 = x := by
          rw [two_nsmul]; conv_lhs => rhs; rw [heq]
          exact hsum.trans hd
        let d' : msg S hS → ℕ := fun g ↦ if g = g₀ then d g₀ - 1 else d g
        have hd'_sum : (∑ g : msg S hS, d' g • g.1) = g₀.1 := by
          have hsp := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d g • g.1)
            (Finset.mem_univ g₀)
          have hsp' := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d' g • g.1)
            (Finset.mem_univ g₀)
          have her : ∑ g ∈ Finset.univ.erase g₀, d' g • g.1 =
              ∑ g ∈ Finset.univ.erase g₀, d g • g.1 :=
            Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
          have hgv : g₀.1 + (∑ g : msg S hS, d' g • g.1) = x := by
            rw [← hsp', her]
            simp only [d', ↓reduceIte]
            have hdecomp : d g₀ • g₀.1 = g₀.1 + (d g₀ - 1) • g₀.1 := by
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hsub : 1 + (d g₀ - 1) = d g₀ := Nat.add_sub_of_le hg₀
              calc
                d g₀ * g₀.1 i = (1 + (d g₀ - 1)) * g₀.1 i := by rw [hsub]
                _ = g₀.1 i + (d g₀ - 1) * g₀.1 i := by ring
            rw [← add_assoc, ← hdecomp, hsp, hd]
          exact add_left_cancel (a := g₀.1) (by rw [hgv, ← hx2, two_nsmul])
        have hd'_wt : 2 ≤ ∑ g : msg S hS, d' g := by
          have hsp := Finset.add_sum_erase Finset.univ d (Finset.mem_univ g₀)
          have hsp' := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ g₀)
          have her : ∑ g ∈ Finset.univ.erase g₀, d' g = ∑ g ∈ Finset.univ.erase g₀, d g :=
            Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
          have hd'0 : d' g₀ = d g₀ - 1 := by simp [d']
          omega
        obtain ⟨g₁, w, _, hwS, hw0, hsum'⟩ := exists_add_decomp_of_two_le_sum d' hd'_wt
        rw [hd'_sum] at hsum'
        have hg₁_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₁.2)
        have hg₁_eq : g₁.1 = g₀.1 :=
          hg₀_msg.2.2 g₁.1 hg₁_msg.1 hg₁_msg.2.1 (leMonoid_iff.mpr ⟨w, hwS, hsum'⟩)
        exact hw0 (add_left_cancel (a := g₀.1) (by rw [hg₁_eq] at hsum'; rw [hsum', add_zero]))
      obtain ⟨e, he_mult, he_le⟩ := (isStrong_iff.mp hstrong) g₀.1
        hg₀_msg.1 hg₀_msg.2.1 v hvS hv0 hg₀_ne_v
      exact (mem_apSet_iff.mp hx).2 e he_mult ((hsum.trans hd) ▸ he_le)
    have h1 := h_le2 c hc
    have h2 := h_le2 c₁ hc₁
    by_cases hx0 : x = 0
    · have hc0 : c = 0 := (sum_msg_eq_zero_iff c).mp (hc.trans hx0)
      have hc₁0 : c₁ = 0 := (sum_msg_eq_zero_iff c₁).mp (hc₁.trans hx0)
      simp [hc0, hc₁0]
    · have hc_pos : 1 ≤ ∑ g : msg S hS, c g := by
        by_contra h0
        have hzero : c = 0 := by
          ext g; exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)).trans (by omega))
        exact hx0 (hc.symm.trans ((sum_msg_eq_zero_iff c).mpr hzero))
      have hc₁_pos : 1 ≤ ∑ g : msg S hS, c₁ g := by
        by_contra h0
        have hzero : c₁ = 0 := by
          ext g; exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)).trans (by omega))
        exact hx0 (hc₁.symm.trans ((sum_msg_eq_zero_iff c₁).mpr hzero))
      have h_not12 : ¬ (∑ g : msg S hS, c g = 1 ∧ ∑ g : msg S hS, c₁ g = 2) := by
        rintro ⟨hs1, hs2⟩
        obtain ⟨g₁, hg₁⟩ : ∃ g₁ : msg S hS, c g₁ = 1 ∧ ∀ g ≠ g₁, c g = 0 := by
          have hex : ∃ g₁ : msg S hS, 0 < c g₁ := by
            by_contra hno; push Not at hno
            have : ∑ g : msg S hS, c g = 0 :=
              Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
            omega
          obtain ⟨g₁, hg₁_pos⟩ := hex
          have hsp := Finset.add_sum_erase Finset.univ c (Finset.mem_univ g₁)
          refine ⟨g₁, by omega, fun g hg ↦ ?_⟩
          have hle := Finset.single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
          omega
        have hxg₁ : x = g₁.1 := by
          rw [← hc, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c g • g.1)
            (Finset.mem_univ g₁), hg₁.1, one_smul, Finset.sum_eq_zero]
          · simp
          · intro g hg; simp [hg₁.2 g (Finset.mem_erase.mp hg).1]
        obtain ⟨g₂, v, hg₂, hvS, hv0, hsum⟩ := exists_add_decomp_of_two_le_sum c₁ (by omega)
        have hg₁_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₁.2)
        have hg₂_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₂.2)
        have hg₂_eq : g₂.1 = g₁.1 :=
          hg₁_msg.2.2 g₂.1 hg₂_msg.1 hg₂_msg.2.1
            (leMonoid_iff.mpr ⟨v, hvS, hsum.trans (hc₁.trans hxg₁)⟩)
        exact hv0 (add_left_cancel (a := g₁.1)
          (by rw [hg₂_eq] at hsum; rw [hsum, hc₁, hxg₁, add_zero]))
      have h_not21 : ¬ (∑ g : msg S hS, c g = 2 ∧ ∑ g : msg S hS, c₁ g = 1) := by
        rintro ⟨hs2, hs1⟩
        obtain ⟨g₁, hg₁⟩ : ∃ g₁ : msg S hS, c₁ g₁ = 1 ∧ ∀ g ≠ g₁, c₁ g = 0 := by
          have hex : ∃ g₁ : msg S hS, 0 < c₁ g₁ := by
            by_contra hno; push Not at hno
            have : ∑ g : msg S hS, c₁ g = 0 :=
              Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
            omega
          obtain ⟨g₁, hg₁_pos⟩ := hex
          have hsp := Finset.add_sum_erase Finset.univ c₁ (Finset.mem_univ g₁)
          refine ⟨g₁, by omega, fun g hg ↦ ?_⟩
          have hle := Finset.single_le_sum (f := c₁) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
          omega
        have hxg₁ : x = g₁.1 := by
          rw [← hc₁, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₁ g • g.1)
            (Finset.mem_univ g₁), hg₁.1, one_smul, Finset.sum_eq_zero]
          · simp
          · intro g hg; simp [hg₁.2 g (Finset.mem_erase.mp hg).1]
        obtain ⟨g₂, v, hg₂, hvS, hv0, hsum⟩ := exists_add_decomp_of_two_le_sum c (by omega)
        have hg₁_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₁.2)
        have hg₂_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₂.2)
        have hg₂_eq : g₂.1 = g₁.1 :=
          hg₁_msg.2.2 g₂.1 hg₂_msg.1 hg₂_msg.2.1
            (leMonoid_iff.mpr ⟨v, hvS, hsum.trans (hc.trans hxg₁)⟩)
        exact hv0 (add_left_cancel (a := g₁.1)
          (by rw [hg₂_eq] at hsum; rw [hsum, hc, hxg₁, add_zero]))
      omega
  have hw2 := hw_eq c₂ hc₂
  have h_le2 : ∑ g : msg S hS, c₁ g ≤ 2 := by
    by_contra h3
    push Not at h3
    obtain ⟨g₀, v, hg₀, hvS, hv0, hsum⟩ := exists_add_decomp_of_two_le_sum c₁ (by omega)
    have hg₀_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₀.2)
    have hg₀_ne_v : g₀.1 ≠ v := by
      intro heq
      have hx2 : 2 • g₀.1 = x := by
        rw [two_nsmul]; conv_lhs => rhs; rw [heq]
        exact hsum.trans hc₁
      let d' : msg S hS → ℕ := fun g ↦ if g = g₀ then c₁ g₀ - 1 else c₁ g
      have hd'_sum : (∑ g : msg S hS, d' g • g.1) = g₀.1 := by
        have hsp := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₁ g • g.1)
          (Finset.mem_univ g₀)
        have hsp' := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d' g • g.1)
          (Finset.mem_univ g₀)
        have her : ∑ g ∈ Finset.univ.erase g₀, d' g • g.1 =
            ∑ g ∈ Finset.univ.erase g₀, c₁ g • g.1 :=
          Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
        have hgv : g₀.1 + (∑ g : msg S hS, d' g • g.1) = x := by
          rw [← hsp', her]
          simp only [d', ↓reduceIte]
          have hdecomp : c₁ g₀ • g₀.1 = g₀.1 + (c₁ g₀ - 1) • g₀.1 := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hsub : 1 + (c₁ g₀ - 1) = c₁ g₀ := Nat.add_sub_of_le hg₀
            calc
              c₁ g₀ * g₀.1 i = (1 + (c₁ g₀ - 1)) * g₀.1 i := by rw [hsub]
              _ = g₀.1 i + (c₁ g₀ - 1) * g₀.1 i := by ring
          rw [← add_assoc, ← hdecomp, hsp, hc₁]
        exact add_left_cancel (a := g₀.1) (by rw [hgv, ← hx2, two_nsmul])
      have hd'_wt : 2 ≤ ∑ g : msg S hS, d' g := by
        have hsp := Finset.add_sum_erase Finset.univ c₁ (Finset.mem_univ g₀)
        have hsp' := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ g₀)
        have her : ∑ g ∈ Finset.univ.erase g₀, d' g = ∑ g ∈ Finset.univ.erase g₀, c₁ g :=
          Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
        have hd'0 : d' g₀ = c₁ g₀ - 1 := by simp [d']
        omega
      obtain ⟨g₁, w, _, hwS, hw0, hsum'⟩ := exists_add_decomp_of_two_le_sum d' hd'_wt
      rw [hd'_sum] at hsum'
      have hg₁_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₁.2)
      have hg₁_eq : g₁.1 = g₀.1 :=
        hg₀_msg.2.2 g₁.1 hg₁_msg.1 hg₁_msg.2.1 (leMonoid_iff.mpr ⟨w, hwS, hsum'⟩)
      exact hw0 (add_left_cancel (a := g₀.1) (by rw [hg₁_eq] at hsum'; rw [hsum', add_zero]))
    obtain ⟨e, he_mult, he_le⟩ := (isStrong_iff.mp hstrong) g₀.1
      hg₀_msg.1 hg₀_msg.2.1 v hvS hv0 hg₀_ne_v
    exact (mem_apSet_iff.mp hx).2 e he_mult ((hsum.trans hc₁) ▸ he_le)
  have hwt_cases : ∑ g : msg S hS, c₁ g = 0 ∨ ∑ g : msg S hS, c₁ g = 1 ∨
      ∑ g : msg S hS, c₁ g = 2 := by omega
  rcases hwt_cases with h0 | h1 | h2
  · have hc₁0 : c₁ = 0 := by
      ext g; exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)).trans (by omega))
    have hc₂0 : c₂ = 0 := by
      ext g; exact Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)).trans (by omega))
    rw [hc₁0, hc₂0]
  · obtain ⟨g₁, hg₁⟩ : ∃ g₁ : msg S hS, c₁ g₁ = 1 ∧ ∀ g ≠ g₁, c₁ g = 0 := by
      have hex : ∃ g₁ : msg S hS, 0 < c₁ g₁ := by
        by_contra hno; push Not at hno
        have : ∑ g : msg S hS, c₁ g = 0 :=
          Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
        omega
      obtain ⟨g₁, hg₁_pos⟩ := hex
      have hsp := Finset.add_sum_erase Finset.univ c₁ (Finset.mem_univ g₁)
      refine ⟨g₁, by omega, fun g hg ↦ ?_⟩
      have hle := Finset.single_le_sum (f := c₁) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
      omega
    obtain ⟨g₂, hg₂⟩ : ∃ g₂ : msg S hS, c₂ g₂ = 1 ∧ ∀ g ≠ g₂, c₂ g = 0 := by
      have hex : ∃ g₂ : msg S hS, 0 < c₂ g₂ := by
        by_contra hno; push Not at hno
        have : ∑ g : msg S hS, c₂ g = 0 :=
          Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
        omega
      obtain ⟨g₂, hg₂_pos⟩ := hex
      have hsp := Finset.add_sum_erase Finset.univ c₂ (Finset.mem_univ g₂)
      refine ⟨g₂, by omega, fun g hg ↦ ?_⟩
      have hle := Finset.single_le_sum (f := c₂) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
      omega
    have hxg₁ : x = g₁.1 := by
      rw [← hc₁, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₁ g • g.1)
        (Finset.mem_univ g₁), hg₁.1, one_smul, Finset.sum_eq_zero]
      · simp
      · intro g hg; simp [hg₁.2 g (Finset.mem_erase.mp hg).1]
    have hxg₂ : x = g₂.1 := by
      rw [← hc₂, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₂ g • g.1)
        (Finset.mem_univ g₂), hg₂.1, one_smul, Finset.sum_eq_zero]
      · simp
      · intro g hg; simp [hg₂.2 g (Finset.mem_erase.mp hg).1]
    have hg12 : g₁ = g₂ := Subtype.ext (hxg₁.symm.trans hxg₂)
    subst hg12
    ext g
    by_cases hg : g = g₁
    · subst hg; rw [hg₁.1, hg₂.1]
    · rw [hg₁.2 g hg, hg₂.2 g hg]
  · have h_single_two : ∀ d : msg S hS → ℕ, (∑ g : msg S hS, d g • g.1) = x →
        ∑ g : msg S hS, d g = 2 → ∃ g₀ : msg S hS, d g₀ = 2 ∧ ∀ g ≠ g₀, d g = 0 := by
      intro d hd hsum2
      obtain ⟨g₀, v, hg₀, hvS, hv0, hsum⟩ := exists_add_decomp_of_two_le_sum d (by omega)
      have hg₀_msg := mem_msgSet_iff.mp ((mem_msg_iff hS).mp g₀.2)
      have hd_single_two : ∃ g₁ : msg S hS, v = g₁.1 ∧
          ∀ g : msg S hS, (if g = g₀ then d g₀ - 1 else d g) = if g = g₁ then 1 else 0 := by
        let d' : msg S hS → ℕ := fun g ↦ if g = g₀ then d g₀ - 1 else d g
        have hd'_wt : ∑ g : msg S hS, d' g = 1 := by
          have hsp := Finset.add_sum_erase Finset.univ d (Finset.mem_univ g₀)
          have hsp' := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ g₀)
          have her : ∑ g ∈ Finset.univ.erase g₀, d' g = ∑ g ∈ Finset.univ.erase g₀, d g :=
            Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
          have hd'0 : d' g₀ = d g₀ - 1 := by simp [d']
          omega
        have hex : ∃ g₁ : msg S hS, 0 < d' g₁ := by
          by_contra hno; push Not at hno
          have : ∑ g : msg S hS, d' g = 0 :=
            Finset.sum_eq_zero fun g _ ↦ Nat.eq_zero_of_le_zero (hno g)
          omega
        obtain ⟨g₁, hg₁_pos⟩ := hex
        have hsp := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ g₁)
        have hd'1 : d' g₁ = 1 ∧ ∀ g ≠ g₁, d' g = 0 := by
          refine ⟨by omega, fun g hg ↦ ?_⟩
          have hle := Finset.single_le_sum (f := d') (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ g⟩)
          omega
        have hv_eq : v = g₁.1 := by
          have hv_def : v = ∑ g : msg S hS, d' g • g.1 := by
            apply add_left_cancel (a := g₀.1)
            rw [hsum]
            have hsp0 := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d g • g.1)
              (Finset.mem_univ g₀)
            have hsp0' := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d' g • g.1)
              (Finset.mem_univ g₀)
            have her : ∑ g ∈ Finset.univ.erase g₀, d' g • g.1 =
                ∑ g ∈ Finset.univ.erase g₀, d g • g.1 :=
              Finset.sum_congr rfl fun g hg ↦ by simp [d', (Finset.mem_erase.mp hg).1]
            rw [← hsp0, ← hsp0', her]
            simp only [d', ↓reduceIte]
            have hdecomp : d g₀ • g₀.1 = g₀.1 + (d g₀ - 1) • g₀.1 := by
              ext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hsub : 1 + (d g₀ - 1) = d g₀ := Nat.add_sub_of_le hg₀
              calc
                d g₀ * g₀.1 i = (1 + (d g₀ - 1)) * g₀.1 i := by rw [hsub]
                _ = g₀.1 i + (d g₀ - 1) * g₀.1 i := by ring
            rw [hdecomp, add_assoc]
          rw [hv_def, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ d' g • g.1)
            (Finset.mem_univ g₁), hd'1.1, one_smul, Finset.sum_eq_zero]
          · simp
          · intro g hg; simp [hd'1.2 g (Finset.mem_erase.mp hg).1]
        refine ⟨g₁, hv_eq, fun g ↦ ?_⟩
        by_cases hgg₁ : g = g₁
        · subst hgg₁
          simp only [↓reduceIte]
          exact hd'1.1
        · simp only [hgg₁, ↓reduceIte]
          exact hd'1.2 g hgg₁
      obtain ⟨g₁, hv_eq, hd'_vals⟩ := hd_single_two
      have hg₀₁ : g₀ = g₁ := by
        by_contra hne
        obtain ⟨e, he_mult, he_le⟩ := (isStrong_iff.mp hstrong) g₀.1
          hg₀_msg.1 hg₀_msg.2.1 v hvS hv0 (fun h ↦ hne (Subtype.ext (h.trans hv_eq)))
        exact (mem_apSet_iff.mp hx).2 e he_mult ((hsum.trans hd) ▸ he_le)
      subst hg₀₁
      have hg₀_val := hd'_vals g₀
      simp only [↓reduceIte] at hg₀_val
      refine ⟨g₀, by omega, fun g hg ↦ ?_⟩
      have hgv := hd'_vals g
      simp only [hg, ↓reduceIte] at hgv
      exact hgv
    have hw2' : ∑ g : msg S hS, c₂ g = 2 := hw2.trans h2
    obtain ⟨g₁, hg₁⟩ := h_single_two c₁ hc₁ h2
    obtain ⟨g₂, hg₂⟩ := h_single_two c₂ hc₂ hw2'
    have hxg₁ : x = 2 • g₁.1 := by
      rw [← hc₁, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₁ g • g.1)
        (Finset.mem_univ g₁), hg₁.1, Finset.sum_eq_zero]
      · simp
      · intro g hg; simp [hg₁.2 g (Finset.mem_erase.mp hg).1]
    have hxg₂ : x = 2 • g₂.1 := by
      rw [← hc₂, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₂ g • g.1)
        (Finset.mem_univ g₂), hg₂.1, Finset.sum_eq_zero]
      · simp
      · intro g hg; simp [hg₂.2 g (Finset.mem_erase.mp hg).1]
    have hg12 : g₁ = g₂ := by
      apply Subtype.ext
      ext i
      have hi : 2 * g₁.1 i = 2 * g₂.1 i := congrFun (hxg₁.symm.trans hxg₂) i
      omega
    subst hg12
    ext g
    by_cases hg : g = g₁
    · subst hg; rw [hg₁.1, hg₂.1]
    · rw [hg₁.2 g hg, hg₂.2 g hg]

/-- Repaired Lemma `\ref{lemaAperys}`: `S` is strong if and only if
$\mathrm{Ap}(S, E) = A \sqcup B \sqcup \{0\}$ for some $B \subseteq 2A$ AND every element of
$\mathrm{Ap}(S, E)$ has a unique $\mathrm{msg}(S)$-expression. -/
theorem isStrong_iff_apSet_multSet_and_unique_expr {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    (hS : S.FG) :
    IsStrong S ↔
      (∃ B : Set (Fin p → ℕ), B ⊆ (fun a ↦ 2 • a) '' extraGensSet S ∧
        apSet S (multSet S) = extraGensSet S ∪ B ∪ {0}) ∧
      ∀ x ∈ apSet S (multSet S), HasUniqueMsgExpr S hS x := by
  classical
  refine ⟨fun hstrong ↦ ⟨apSet_multSet_eq_of_isStrong hstrong,
    fun x hx ↦ unique_msgExpr_of_isStrong_of_mem_apSet hS hstrong hx⟩, ?_⟩
  rintro ⟨⟨B, hB_sub, hap_eq⟩, huniq⟩
  rw [isStrong_iff]
  intro x hxS hx0 y hyS hy0 hxy
  have hx_cl : x ∈ AddSubmonoid.closure (msg S hS : Set (Fin p → ℕ)) := by
    rwa [coe_msg, closure_msgSet_eq hS]
  have hy_cl : y ∈ AddSubmonoid.closure (msg S hS : Set (Fin p → ℕ)) := by
    rwa [coe_msg, closure_msgSet_eq hS]
  obtain ⟨α₀, -, hα₀⟩ := AddSubmonoid.mem_closure_finset.mp hx_cl
  obtain ⟨β₀, -, hβ₀⟩ := AddSubmonoid.mem_closure_finset.mp hy_cl
  let α : msg S hS → ℕ := fun g ↦ α₀ g.1
  let β : msg S hS → ℕ := fun g ↦ β₀ g.1
  have hα : (∑ g : msg S hS, α g • g.1) = x := by
    change (∑ g : msg S hS, α₀ g.1 • g.1) = x
    rw [Finset.sum_coe_sort (msg S hS) (fun a ↦ α₀ a • a)]
    exact hα₀
  have hβ : (∑ g : msg S hS, β g • g.1) = y := by
    change (∑ g : msg S hS, β₀ g.1 • g.1) = y
    rw [Finset.sum_coe_sort (msg S hS) (fun a ↦ β₀ a • a)]
    exact hβ₀
  by_cases hmult : ∃ g : msg S hS, g.1 ∈ multSet S ∧ 1 ≤ α g + β g
  · obtain ⟨g, hg_mult, hg_pos⟩ := hmult
    let rem : Fin p → ℕ := (α g + β g - 1) • g.1 +
      ∑ g' ∈ Finset.univ.erase g, (α g' + β g') • g'.1
    have hrem_mem : rem ∈ S := by
      refine S.add_mem (S.nsmul_mem (multSet_subset S hg_mult) _) ?_
      exact S.sum_mem fun g' _ ↦ S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g'.2)) _
    have hsum : g.1 + rem = x + y := by
      dsimp only [rem]
      have hdecomp : (α g + β g) • g.1 = g.1 + (α g + β g - 1) • g.1 := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : 1 + (α g + β g - 1) = α g + β g := Nat.add_sub_of_le hg_pos
        calc
          (α g + β g) * g.1 i = (1 + (α g + β g - 1)) * g.1 i := by rw [hsub]
          _ = g.1 i + (α g + β g - 1) * g.1 i := by ring
      rw [← add_assoc, ← hdecomp,
        Finset.add_sum_erase Finset.univ (fun g' : msg S hS ↦ (α g' + β g') • g'.1)
          (Finset.mem_univ g), ← hα, ← hβ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g' _ ↦ funext fun i ↦ by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
    exact ⟨g.1, hg_mult, leMonoid_iff.mpr ⟨rem, hrem_mem, hsum⟩⟩
  · push Not at hmult
    by_contra hno
    push Not at hno
    have hxy_ap : x + y ∈ apSet S (multSet S) := mem_apSet_iff.mpr ⟨S.add_mem hxS hyS, hno⟩
    have hxy_in := hap_eq ▸ hxy_ap
    simp only [Set.mem_union, Set.mem_singleton_iff] at hxy_in
    rcases hxy_in with (hxyA | hxyB) | hxy0
    · have hxy_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp hxyA).1
      have hx_eq : x = x + y := hxy_msg.2.2 x hxS hx0 (leMonoid_iff.mpr ⟨y, hyS, rfl⟩)
      exact hy0 (add_left_cancel (a := x) (by rw [← hx_eq, add_zero]))
    · obtain ⟨a, haA, ha2⟩ := hB_sub hxyB
      have ha_msg : a ∈ msg S hS := (mem_msg_iff hS).mpr (mem_extraGensSet_iff.mp haA).1
      let g_a : msg S hS := ⟨a, ha_msg⟩
      let c₁ : msg S hS → ℕ := fun g ↦ α g + β g
      let c₂ : msg S hS → ℕ := fun g ↦ if g = g_a then 2 else 0
      have hc₁ : (∑ g : msg S hS, c₁ g • g.1) = x + y := by
        dsimp only [c₁]
        rw [← hα, ← hβ, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ ↦ funext fun i ↦ by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
      have hc₂ : (∑ g : msg S hS, c₂ g • g.1) = x + y := by
        rw [← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ c₂ g • g.1)
          (Finset.mem_univ g_a), Finset.sum_eq_zero]
        · simp [c₂, g_a, ha2]
        · intro g hg; simp [c₂, (Finset.mem_erase.mp hg).1]
      have hc12 : c₁ = c₂ := (hasUniqueMsgExpr_iff.mp (huniq (x + y) hxy_ap)) c₁ c₂ hc₁ hc₂
      have hα_other : ∀ g ≠ g_a, α g = 0 := fun g hg ↦ by
        have h := congrFun hc12 g
        simp only [c₁, c₂, hg, ↓reduceIte, Nat.add_eq_zero_iff] at h
        exact h.1
      have hβ_other : ∀ g ≠ g_a, β g = 0 := fun g hg ↦ by
        have h := congrFun hc12 g
        simp only [c₁, c₂, hg, ↓reduceIte, Nat.add_eq_zero_iff] at h
        exact h.2
      have hα_pos : 0 < α g_a := by
        by_contra h0
        have hα_ga0 : α g_a = 0 := Nat.eq_zero_of_not_pos h0
        have hα0 : α = 0 := by
          ext g; by_cases hg : g = g_a
          · subst hg; exact hα_ga0
          · exact hα_other g hg
        exact hx0 (hα.symm.trans ((sum_msg_eq_zero_iff α).mpr hα0))
      have hβ_pos : 0 < β g_a := by
        by_contra h0
        have hβ_ga0 : β g_a = 0 := Nat.eq_zero_of_not_pos h0
        have hβ0 : β = 0 := by
          ext g; by_cases hg : g = g_a
          · subst hg; exact hβ_ga0
          · exact hβ_other g hg
        exact hy0 (hβ.symm.trans ((sum_msg_eq_zero_iff β).mpr hβ0))
      have hsum_ga : α g_a + β g_a = 2 := by
        have h := congrFun hc12 g_a
        simp only [c₁, c₂, ↓reduceIte] at h
        exact h
      have hα_ga : α g_a = 1 := by omega
      have hβ_ga : β g_a = 1 := by omega
      have hx_a : x = a := by
        rw [← hα, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ α g • g.1)
          (Finset.mem_univ g_a), hα_ga, one_smul, Finset.sum_eq_zero]
        · simp [g_a]
        · intro g hg; simp [hα_other g (Finset.mem_erase.mp hg).1]
      have hy_a : y = a := by
        rw [← hβ, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ β g • g.1)
          (Finset.mem_univ g_a), hβ_ga, one_smul, Finset.sum_eq_zero]
        · simp [g_a]
        · intro g hg; simp [hβ_other g (Finset.mem_erase.mp hg).1]
      exact hxy (hx_a.trans hy_a.symm)
    · exact hx0 (funext fun i ↦ (Nat.add_eq_zero_iff.mp (congrFun hxy0 i)).1)

end AperyCharacterization

/-! ### Generator-Level Criterion (`CheckStrongByGenerators`) -/

section CheckByGenerators

/-- Proposition `\ref{CheckStrongByGenerators}`: an affine semigroup `S` with minimal generating
set $E \sqcup A$ ($E = \mathrm{Mult}(S)$, $A = \mathrm{msg}(S) \setminus E$) is strong if and only
if for all $a_1, a_2 \in A$ with $a_1 \neq a_2$ there exists $e_1 \in E$ with
$a_1 + a_2 - e_1 \in S$, and for every $a_1 \in A$ there exists $e_2 \in E$ with
$3a_1 - e_2 \in S$. -/
theorem isStrong_iff_forall_extraGens {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    IsStrong S ↔
      (∀ a₁ ∈ extraGensSet S, ∀ a₂ ∈ extraGensSet S, a₁ ≠ a₂ →
        ∃ e₁ ∈ multSet S, leMonoid S e₁ (a₁ + a₂)) ∧
      (∀ a₁ ∈ extraGensSet S, ∃ e₂ ∈ multSet S, leMonoid S e₂ (3 • a₁)) := by
  classical
  rw [isStrong_iff]
  constructor
  · intro hstrong
    refine ⟨fun a₁ ha₁ a₂ ha₂ hne ↦ ?_, fun a₁ ha₁ ↦ ?_⟩
    · have ha₁_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₁).1
      have ha₂_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₂).1
      exact hstrong a₁ ha₁_msg.1 ha₁_msg.2.1 a₂ ha₂_msg.1 ha₂_msg.2.1 hne
    · have ha₁_msg := mem_msgSet_iff.mp (mem_extraGensSet_iff.mp ha₁).1
      have ha₁S : a₁ ∈ S := ha₁_msg.1
      have ha₁0 : a₁ ≠ 0 := ha₁_msg.2.1
      have h2a₁_ne : a₁ ≠ 2 • a₁ := fun heq ↦ ha₁0 (funext fun i ↦ by
        have hi := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        change a₁ i = 0
        omega)
      have h2a₁0 : 2 • a₁ ≠ 0 := fun h0 ↦ h2a₁_ne (by
        have h : 2 • a₁ = 0 := h0
        exfalso
        exact ha₁0 (funext fun i ↦ by
          have hi := congrFun h i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          omega))
      have hsum : a₁ + 2 • a₁ = 3 • a₁ := by
        rw [two_nsmul, show 3 • a₁ = a₁ + a₁ + a₁ by rw [succ_nsmul, two_nsmul], add_assoc]
      rw [← hsum]
      exact hstrong a₁ ha₁S ha₁0 (2 • a₁) (S.nsmul_mem ha₁S 2) h2a₁0 h2a₁_ne
  · rintro ⟨hpair, hcube⟩ x hxS hx0 y hyS hy0 hxy
    have hx_cl : x ∈ AddSubmonoid.closure (msg S hS : Set (Fin p → ℕ)) := by
      rwa [coe_msg, closure_msgSet_eq hS]
    have hy_cl : y ∈ AddSubmonoid.closure (msg S hS : Set (Fin p → ℕ)) := by
      rwa [coe_msg, closure_msgSet_eq hS]
    obtain ⟨α₀, -, hα₀⟩ := AddSubmonoid.mem_closure_finset.mp hx_cl
    obtain ⟨β₀, -, hβ₀⟩ := AddSubmonoid.mem_closure_finset.mp hy_cl
    let α : msg S hS → ℕ := fun g ↦ α₀ g.1
    let β : msg S hS → ℕ := fun g ↦ β₀ g.1
    have hα : (∑ g : msg S hS, α g • g.1) = x := by
      change (∑ g : msg S hS, α₀ g.1 • g.1) = x
      rw [Finset.sum_coe_sort (msg S hS) (fun a ↦ α₀ a • a)]
      exact hα₀
    have hβ : (∑ g : msg S hS, β g • g.1) = y := by
      change (∑ g : msg S hS, β₀ g.1 • g.1) = y
      rw [Finset.sum_coe_sort (msg S hS) (fun a ↦ β₀ a • a)]
      exact hβ₀
    by_cases hmult : ∃ g : msg S hS, g.1 ∈ multSet S ∧ 1 ≤ α g + β g
    · obtain ⟨g, hg_mult, hg_pos⟩ := hmult
      let rem : Fin p → ℕ := (α g + β g - 1) • g.1 +
        ∑ g' ∈ Finset.univ.erase g, (α g' + β g') • g'.1
      have hrem_mem : rem ∈ S := by
        refine S.add_mem (S.nsmul_mem (multSet_subset S hg_mult) _) ?_
        exact S.sum_mem fun g' _ ↦ S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g'.2)) _
      have hsum : g.1 + rem = x + y := by
        dsimp only [rem]
        have hdecomp : (α g + β g) • g.1 = g.1 + (α g + β g - 1) • g.1 := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hsub : 1 + (α g + β g - 1) = α g + β g := Nat.add_sub_of_le hg_pos
          calc
            (α g + β g) * g.1 i = (1 + (α g + β g - 1)) * g.1 i := by rw [hsub]
            _ = g.1 i + (α g + β g - 1) * g.1 i := by ring
        rw [← add_assoc, ← hdecomp,
          Finset.add_sum_erase Finset.univ (fun g' : msg S hS ↦ (α g' + β g') • g'.1)
            (Finset.mem_univ g), ← hα, ← hβ, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g' _ ↦ funext fun i ↦ by
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
      exact ⟨g.1, hg_mult, leMonoid_iff.mpr ⟨rem, hrem_mem, hsum⟩⟩
    · push Not at hmult
      have hα_extra : ∀ g : msg S hS, 0 < α g → g.1 ∈ extraGensSet S := fun g hg ↦
        mem_extraGensSet_iff.mpr ⟨(mem_msg_iff hS).mp g.2, fun hm ↦ by have := hmult g hm; omega⟩
      have hβ_extra : ∀ g : msg S hS, 0 < β g → g.1 ∈ extraGensSet S := fun g hg ↦
        mem_extraGensSet_iff.mpr ⟨(mem_msg_iff hS).mp g.2, fun hm ↦ by have := hmult g hm; omega⟩
      have hex_α : ∃ g₁ : msg S hS, 0 < α g₁ := by
        by_contra hno; push Not at hno
        have hα0 : α = 0 := by ext g; exact Nat.eq_zero_of_le_zero (hno g)
        exact hx0 (hα.symm.trans ((sum_msg_eq_zero_iff α).mpr hα0))
      have hex_β : ∃ g₂ : msg S hS, 0 < β g₂ := by
        by_contra hno; push Not at hno
        have hβ0 : β = 0 := by ext g; exact Nat.eq_zero_of_le_zero (hno g)
        exact hy0 (hβ.symm.trans ((sum_msg_eq_zero_iff β).mpr hβ0))
      by_cases hdiff : ∃ g₁ g₂ : msg S hS, 0 < α g₁ ∧ 0 < β g₂ ∧ g₁ ≠ g₂
      · obtain ⟨g₁, g₂, hα₁, hβ₂, hg12⟩ := hdiff
        obtain ⟨e₁, he₁_mult, he₁_le⟩ := hpair g₁.1 (hα_extra g₁ hα₁) g₂.1 (hβ_extra g₂ hβ₂)
          (fun h ↦ hg12 (Subtype.ext h))
        obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp he₁_le
        let rest : Fin p → ℕ := (α g₁ - 1) • g₁.1 + (β g₂ - 1) • g₂.1 +
          (∑ g ∈ Finset.univ.erase g₁, α g • g.1) +
          (∑ g ∈ Finset.univ.erase g₂, β g • g.1) + u
        have hrest_mem : rest ∈ S := by
          refine S.add_mem (S.add_mem (S.add_mem (S.add_mem ?_ ?_) ?_) ?_) huS
          · exact S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g₁.2)) _
          · exact S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g₂.2)) _
          · exact S.sum_mem fun g _ ↦ S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g.2)) _
          · exact S.sum_mem fun g _ ↦ S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g.2)) _
        have hsum_xy : e₁ + rest = x + y := by
          have hx_sp := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ α g • g.1)
            (Finset.mem_univ g₁)
          have hy_sp := Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ β g • g.1)
            (Finset.mem_univ g₂)
          have hα_decomp : α g₁ • g₁.1 = g₁.1 + (α g₁ - 1) • g₁.1 := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hsub : 1 + (α g₁ - 1) = α g₁ := Nat.add_sub_of_le hα₁
            calc
              α g₁ * g₁.1 i = (1 + (α g₁ - 1)) * g₁.1 i := by rw [hsub]
              _ = g₁.1 i + (α g₁ - 1) * g₁.1 i := by ring
          have hβ_decomp : β g₂ • g₂.1 = g₂.1 + (β g₂ - 1) • g₂.1 := by
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hsub : 1 + (β g₂ - 1) = β g₂ := Nat.add_sub_of_le hβ₂
            calc
              β g₂ * g₂.1 i = (1 + (β g₂ - 1)) * g₂.1 i := by rw [hsub]
              _ = g₂.1 i + (β g₂ - 1) * g₂.1 i := by ring
          calc
            e₁ + rest = (e₁ + u) + ((α g₁ - 1) • g₁.1 + ∑ g ∈ Finset.univ.erase g₁, α g • g.1) +
                ((β g₂ - 1) • g₂.1 + ∑ g ∈ Finset.univ.erase g₂, β g • g.1) := by
              dsimp only [rest]; abel
            _ = (g₁.1 + g₂.1) + ((α g₁ - 1) • g₁.1 + ∑ g ∈ Finset.univ.erase g₁, α g • g.1) +
                ((β g₂ - 1) • g₂.1 + ∑ g ∈ Finset.univ.erase g₂, β g • g.1) := by rw [hu_eq]
            _ = (α g₁ • g₁.1 + ∑ g ∈ Finset.univ.erase g₁, α g • g.1) +
                (β g₂ • g₂.1 + ∑ g ∈ Finset.univ.erase g₂, β g • g.1) := by
              rw [hα_decomp, hβ_decomp]; abel
            _ = x + y := by rw [hx_sp, hy_sp, hα, hβ]
        exact ⟨e₁, he₁_mult, leMonoid_iff.mpr ⟨rest, hrest_mem, hsum_xy⟩⟩
      · push Not at hdiff
        obtain ⟨g₀, hα₀_pos⟩ := hex_α
        obtain ⟨g₀', hβ₀_pos⟩ := hex_β
        have hg_eq : g₀ = g₀' := by
          by_contra hne
          exact hne (hdiff g₀ g₀' hα₀_pos hβ₀_pos)
        subst hg_eq
        have hα_only : ∀ g ≠ g₀, α g = 0 := fun g hg ↦ by
          by_contra hne
          exact hg (hdiff g g₀ (Nat.pos_of_ne_zero hne) hβ₀_pos)
        have hβ_only : ∀ g ≠ g₀, β g = 0 := fun g hg ↦ by
          by_contra hne
          exact hg (hdiff g₀ g hα₀_pos (Nat.pos_of_ne_zero hne)).symm
        have hx_eq : x = α g₀ • g₀.1 := by
          rw [← hα, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ α g • g.1)
            (Finset.mem_univ g₀), Finset.sum_eq_zero]
          · simp
          · intro g hg; simp [hα_only g (Finset.mem_erase.mp hg).1]
        have hy_eq : y = β g₀ • g₀.1 := by
          rw [← hβ, ← Finset.add_sum_erase Finset.univ (fun g : msg S hS ↦ β g • g.1)
            (Finset.mem_univ g₀), Finset.sum_eq_zero]
          · simp
          · intro g hg; simp [hβ_only g (Finset.mem_erase.mp hg).1]
        have hαβ_ne : α g₀ ≠ β g₀ := fun heq ↦ hxy (by rw [hx_eq, hy_eq, heq])
        have h3_le : 3 ≤ α g₀ + β g₀ := by omega
        obtain ⟨e₂, he₂_mult, he₂_le⟩ := hcube g₀.1 (hα_extra g₀ hα₀_pos)
        obtain ⟨u, huS, hu_eq⟩ := leMonoid_iff.mp he₂_le
        refine ⟨e₂, he₂_mult, leMonoid_iff.mpr ⟨(α g₀ + β g₀ - 3) • g₀.1 + u,
          S.add_mem (S.nsmul_mem (msgSet_subset S ((mem_msg_iff hS).mp g₀.2)) _) huS, ?_⟩⟩
        calc
          e₂ + ((α g₀ + β g₀ - 3) • g₀.1 + u) = (e₂ + u) + (α g₀ + β g₀ - 3) • g₀.1 := by abel
          _ = 3 • g₀.1 + (α g₀ + β g₀ - 3) • g₀.1 := by rw [hu_eq]
          _ = (α g₀ + β g₀) • g₀.1 := by rw [← add_nsmul, Nat.add_sub_of_le h3_le]
          _ = x + y := by rw [hx_eq, hy_eq, add_nsmul]

end CheckByGenerators

end Papers.arxiv_2606_28420
