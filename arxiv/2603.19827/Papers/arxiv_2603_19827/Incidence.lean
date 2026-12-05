module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Richter-Gebert, "An almost trivial
   observation about the icosahedron", arXiv:2603.19827, https://arxiv.org/abs/2603.19827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19827.CanonicalIcosahedron
public import Papers.arxiv_2603_19827.Projection
public import Papers.arxiv_2603_19827.Rigidity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Incidence Theorems and Irreversibility via Linear Morph

Section 6 incidence consequences and linear-morph irreversibility for the icosahedral coplanarity
configuration `D` from Jürgen Richter-Gebert's *An almost trivial observation about the
icosahedron* (`arXiv:2603.19827`, `Kepler.tex:497-510`).

Beyond the 12 pentagonal coplanarities (heuristic count `(12 - 5) * 3 = 21` degrees of freedom vs.
`(5 - 3) * 12 = 24` incidences), every projective image of `stdIco` (`G`) or `stellatedIco` (`G*`)
satisfies 15 forced antipodal quadruple coplanarities spanned by opposite icosahedron edges, and
all six projective join lines of antipodal vertex pairs concur in a unique point. Conversely, the
linear morph `linearMorph` from `stdIco` to a Euclidean-rotated copy `rotStellatedIco` of
`stellatedIco` keeps all opposite edges parallel, all 15 antipodal quadruples coplanar, and all
antipodal lines concurrent on `[0, 1]`, while distorting every one of the 12 pentagons on `(0, 1)`
(`Kepler.tex:509` writes "15 pentagons" in prose for the 12 pentagonal faces of `D`).
-/

public section

open scoped Affine LinearAlgebra.Projectivization MatrixGroups InnerProductSpace Matrix

namespace Papers.arxiv_2603_19827

local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Combinatorics of the 15 Antipodal and Opposite-Edge Quadruples -/

private lemma antipode_ne_self (v : IcoVertex) : v ≠ v.antipode := by decide +revert
private def upperPair15 : Fin 15 → IcoVertex × IcoVertex
  | 0 => (.o0, .o1) | 1 => (.o0, .o2) | 2 => (.o0, .o3) | 3 => (.o0, .o4) | 4 => (.o0, .o5)
  | 5 => (.o1, .o2) | 6 => (.o1, .o3) | 7 => (.o1, .o4) | 8 => (.o1, .o5) | 9 => (.o2, .o3)
  | 10 => (.o2, .o4) | 11 => (.o2, .o5) | 12 => (.o3, .o4) | 13 => (.o3, .o5) | 14 => (.o4, .o5)
private def sameQuadBool (p q : IcoVertex × IcoVertex) : Bool :=
  (p.1 == q.1 || p.1 == q.2 || p.1 == q.1.antipode || p.1 == q.2.antipode) &&
    (p.2 == q.1 || p.2 == q.2 || p.2 == q.1.antipode || p.2 == q.2.antipode)
private lemma quad_eq_of_sameQuadBool {p q : IcoVertex × IcoVertex}
    (hp : p.1 ≠ p.2 ∧ p.1 ≠ p.2.antipode) (hq : q.1 ≠ q.2 ∧ q.1 ≠ q.2.antipode)
    (hs : sameQuadBool p q = true) :
    ({p.1, p.2, p.1.antipode, p.2.antipode} : Finset IcoVertex) =
      {q.1, q.2, q.1.antipode, q.2.antipode} := by
  have hiff : ∀ u₁ v₁ u₂ v₂ : IcoVertex, u₁ ≠ v₁ → u₁ ≠ v₁.antipode → u₂ ≠ v₂ →
      u₂ ≠ v₂.antipode → sameQuadBool (u₁, v₁) (u₂, v₂) = true →
      ∀ x : IcoVertex, (x == u₁ || x == v₁ || x == u₁.antipode || x == v₁.antipode) =
        (x == u₂ || x == v₂ || x == u₂.antipode || x == v₂.antipode) := by
    intro u₁; cases u₁ <;> (intro v₁; cases v₁ <;> decide)
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using
    congrArg (· = true) (hiff p.1 p.2 q.1 q.2 hp.1 hp.2 hq.1 hq.2 hs x)

/-- The 15 four-element antipodal vertex quadruples `{u, v, u.antipode, v.antipode}` with `u ≠ v`
and `u ≠ v.antipode` (`Kepler.tex:504`). -/
def antipodalQuadruples : Finset (Finset IcoVertex) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : IcoVertex × IcoVertex ↦
    p.1 ≠ p.2 ∧ p.1 ≠ p.2.antipode).image fun p ↦ {p.1, p.2, p.1.antipode, p.2.antipode}

/-- Membership characterization for `antipodalQuadruples`. -/
theorem mem_antipodalQuadruples_iff {q : Finset IcoVertex} :
    q ∈ antipodalQuadruples ↔
      ∃ u v : IcoVertex, u ≠ v ∧ u ≠ v.antipode ∧ q = {u, v, u.antipode, v.antipode} := by
  simp only [antipodalQuadruples, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨u, v, ⟨h1, h2⟩, hq⟩ ↦ ⟨u, v, h1, h2, hq.symm⟩,
    fun ⟨u, v, h1, h2, hq⟩ ↦ ⟨u, v, ⟨h1, h2⟩, hq.symm⟩⟩

/-- Every quadruple in `antipodalQuadruples` consists of 4 distinct vertices. -/
theorem card_mem_antipodalQuadruples {q : Finset IcoVertex} (hq : q ∈ antipodalQuadruples) :
    q.card = 4 := by
  obtain ⟨u, v, huv, hua, rfl⟩ := mem_antipodalQuadruples_iff.mp hq
  have hva : v ≠ u.antipode := fun h ↦ hua (by rw [h, IcoVertex.antipode_antipode])
  have huva : u.antipode ≠ v.antipode := fun h ↦ huv (by simpa using congrArg IcoVertex.antipode h)
  rw [Finset.card_insert_of_notMem (by simp [huv, antipode_ne_self u, hua]),
    Finset.card_insert_of_notMem (by simp [hva, antipode_ne_self v]),
    Finset.card_insert_of_notMem (by simp [huva]), Finset.card_singleton]

/-- There are exactly 15 antipodal vertex quadruples (`Kepler.tex:504`). -/
theorem card_antipodalQuadruples : antipodalQuadruples.card = 15 := by
  let f : Fin 15 → Finset IcoVertex := fun i ↦
    {(upperPair15 i).1, (upperPair15 i).2, (upperPair15 i).1.antipode, (upperPair15 i).2.antipode}
  have hp_valid : ∀ i : Fin 15, (upperPair15 i).1 ≠ (upperPair15 i).2 ∧
      (upperPair15 i).1 ≠ (upperPair15 i).2.antipode := by decide
  have hinj : Function.Injective f := by
    have hneq : ∀ i j : Fin 15, i ≠ j → sameQuadBool (upperPair15 i) (upperPair15 j) = false := by
      decide
    intro i j hij; by_contra hne
    have h1 : (upperPair15 i).1 ∈ f j := by rw [← hij]; simp [f]
    have h2 : (upperPair15 i).2 ∈ f j := by rw [← hij]; simp [f]
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have ht : sameQuadBool (upperPair15 i) (upperPair15 j) = true := by
      simp only [sameQuadBool, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨by tauto, by tauto⟩
    exact Bool.false_ne_true ((hneq i j hne).symm.trans ht)
  have heq : antipodalQuadruples = Finset.univ.image f := by
    have hsurj : ∀ u v : IcoVertex, u ≠ v → u ≠ v.antipode →
        ∃ i : Fin 15, sameQuadBool (u, v) (upperPair15 i) = true := by
      intro u; cases u <;> (intro v; cases v <;> decide)
    ext q; simp only [mem_antipodalQuadruples_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, v, h1, h2, hq⟩ ↦ ?_, fun ⟨i, hq⟩ ↦
      ⟨(upperPair15 i).1, (upperPair15 i).2, (hp_valid i).1, (hp_valid i).2, hq.symm⟩⟩
    obtain ⟨i, hi⟩ := hsurj u v h1 h2
    exact ⟨i, (quad_eq_of_sameQuadBool ⟨h1, h2⟩ (hp_valid i) hi).symm.trans hq.symm⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- The four-element vertex quadruples `{u, v, u.antipode, v.antipode}` spanned by opposite edges
`{u, v}` and `{u.antipode, v.antipode}` of `SimpleGraph.icosahedronGraph` (`Kepler.tex:504`). -/
def oppositeEdgeQuadruples : Finset (Finset IcoVertex) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : IcoVertex × IcoVertex ↦
    SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex p.1) (toIcoGraphVertex p.2)).image
    fun p ↦ {p.1, p.2, p.1.antipode, p.2.antipode}

/-- Membership characterization for `oppositeEdgeQuadruples`. -/
theorem mem_oppositeEdgeQuadruples_iff {q : Finset IcoVertex} :
    q ∈ oppositeEdgeQuadruples ↔
      ∃ u v : IcoVertex,
        SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v) ∧
        q = {u, v, u.antipode, v.antipode} := by
  simp only [oppositeEdgeQuadruples, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨u, v, hadj, hq⟩ ↦ ⟨u, v, hadj, hq.symm⟩,
    fun ⟨u, v, hadj, hq⟩ ↦ ⟨u, v, hadj, hq.symm⟩⟩

/-- Every antipodal vertex quadruple is spanned by a pair of opposite edges of the icosahedron,
and conversely (`Kepler.tex:504`). -/
theorem oppositeEdgeQuadruples_eq_antipodalQuadruples :
    oppositeEdgeQuadruples = antipodalQuadruples := by
  have hadj_ne : ∀ u v : IcoVertex,
      SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v) →
      u ≠ v ∧ u ≠ v.antipode := by intro u; cases u <;> decide
  have hadj_or : ∀ u v : IcoVertex, u ≠ v → u ≠ v.antipode →
      SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v) ∨
        SimpleGraph.icosahedronGraph.Adj (toIcoGraphVertex u) (toIcoGraphVertex v.antipode) := by
    intro u; cases u <;> decide
  ext q; rw [mem_oppositeEdgeQuadruples_iff, mem_antipodalQuadruples_iff]
  refine ⟨fun ⟨u, v, hadj, hq⟩ ↦ ⟨u, v, (hadj_ne u v hadj).1, (hadj_ne u v hadj).2, hq⟩,
    fun ⟨u, v, h1, h2, hq⟩ ↦ ?_⟩
  rcases hadj_or u v h1 h2 with hadj | hadj
  · exact ⟨u, v, hadj, hq⟩
  · exact ⟨u, v.antipode, hadj, hq.trans (by ext x; simp [IcoVertex.antipode_antipode]; tauto)⟩

/-! ### 2. Forced Antipodal Coplanarities and Concurrency under `ProjectivelyEquiv` -/

private lemma coplanar_antipodal_of_neg {f : IcoVertex → Vec3} (hf : ∀ w, f w.antipode = -f w)
    (u v : IcoVertex) : Coplanar ℝ ({f u, f v, f u.antipode, f v.antipode} : Set Vec3) := by
  have hle : vectorSpan ℝ ({f u, f v, f u.antipode, f v.antipode} : Set Vec3) ≤
      vectorSpan ℝ ({(0 : Vec3), f u, f v} : Set Vec3) := by
    have hu : f u ∈ vectorSpan ℝ ({0, f u, f v} : Set Vec3) := by
      simpa using vsub_mem_vectorSpan ℝ (p₁ := f u) (p₂ := 0) (by simp) (by simp)
    have hv : f v ∈ vectorSpan ℝ ({0, f u, f v} : Set Vec3) := by
      simpa using vsub_mem_vectorSpan ℝ (p₁ := f v) (p₂ := 0) (by simp) (by simp)
    have hmem : ∀ x ∈ ({f u, f v, f u.antipode, f v.antipode} : Set Vec3),
        x ∈ vectorSpan ℝ ({0, f u, f v} : Set Vec3) := by
      rintro x (rfl | rfl | rfl | rfl)
      exacts [hu, hv, (hf u).symm ▸ Submodule.neg_mem _ hu, (hf v).symm ▸ Submodule.neg_mem _ hv]
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  exact (Submodule.rank_mono hle).trans (coplanar_triple ℝ 0 (f u) (f v))
private lemma mk_mem_joinLine_iff {va vb vx : Fin 4 → ℝ} (ha : va ≠ 0) (hb : vb ≠ 0)
    (hx : vx ≠ 0) :
    Projectivization.mk ℝ vx hx ∈
      Projectivization.joinLine (Projectivization.mk ℝ va ha) (Projectivization.mk ℝ vb hb) ↔
      ∃ ca cb : ℝ, ca • va + cb • vb = vx := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hx, Projectivization.submodule_joinLine,
    Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.mem_sup]
  refine ⟨fun ⟨y₁, hy₁, y₂, hy₂, h⟩ ↦ ?_, fun ⟨ca, cb, h⟩ ↦ ?_⟩
  · obtain ⟨ca, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨cb, rfl⟩ := Submodule.mem_span_singleton.mp hy₂; exact ⟨ca, cb, h⟩
  · exact ⟨ca • va, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      cb • vb, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), h⟩
private lemma toProj3_ne_antipode_of_ne_zero {f : IcoVertex → Vec3}
    (hf : ∀ w, f w.antipode = -f w) {v : IcoVertex} (hv : f v ≠ 0) :
    toProj3 (f v) ≠ toProj3 (f v.antipode) := fun heq ↦ by
  have hfv : f v = -f v := hf v ▸ toProj3_injective heq
  refine hv (PiLp.ext fun i ↦ ?_); have hi := congrArg (fun x : Vec3 ↦ x i) hfv
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢; linarith
private lemma toProj3_zero_mem_joinLine_of_neg {f : IcoVertex → Vec3}
    (hf : ∀ w, f w.antipode = -f w) (v : IcoVertex) :
    toProj3 0 ∈ Projectivization.joinLine (toProj3 (f v)) (toProj3 (f v.antipode)) := by
  rw [hf v, toProj3_eq_mk 0, toProj3_eq_mk (f v), toProj3_eq_mk (-f v), mk_mem_joinLine_iff]
  refine ⟨1 / 2, 1 / 2, ?_⟩; (ext i; fin_cases i <;> simp); norm_num
private lemma linearIndependent_pair_of_antipode {q : IcoVertex → Vec3}
    (hq_anti : ∀ w, q w.antipode = -q w) (hnd : IsNondegenerate q) {u v : IcoVertex}
    (huv : u ≠ v) (hua : u ≠ v.antipode) : LinearIndependent ℝ ![q u, q v] := by
  have hua' : u.antipode ≠ v := fun h ↦ hua (by rw [← h, IcoVertex.antipode_antipode])
  have hnc := hnd.not_collinear_triple u u.antipode v (antipode_ne_self u) huv hua'
  have hqu : q u ≠ 0 := fun h0 ↦
    hnc ((collinear_pair ℝ 0 (q v)).subset (by rintro _ (rfl | rfl | rfl) <;> simp [hq_anti, h0]))
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hg1
    have hqv : q v = (-(g 1)⁻¹ * g 0) • q u := PiLp.ext fun i ↦ by
      have hi := congrArg (fun x : Vec3 ↦ x i) hg
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      field_simp [hg1]; linarith
    refine hnc ?_; rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, q u, ?_⟩; rintro _ (rfl | rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp [hq_anti]⟩, ⟨-(g 1)⁻¹ * g 0, by simp [hqv]⟩]
  rw [hg1, zero_smul, add_zero] at hg
  have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hqu
  intro i; fin_cases i <;> assumption
private lemma unique_antipodal_center_of_antipode {q : IcoVertex → Vec3}
    (hq_anti : ∀ w, q w.antipode = -q w) (hnd : IsNondegenerate q) {c : ℙ ℝ (Fin 4 → ℝ)}
    (hc : ∀ v : IcoVertex,
      c ∈ Projectivization.joinLine (toProj3 (q v)) (toProj3 (q v.antipode))) :
    c = toProj3 0 := by
  induction c using Projectivization.ind with | h w hw =>
  have hspan (v : IcoVertex) : ∃ r : ℝ, !₂[w 0, w 1, w 2] = r • q v := by
    have hv := hc v
    rw [hq_anti v, toProj3_eq_mk (q v), toProj3_eq_mk (-q v), mk_mem_joinLine_iff] at hv
    obtain ⟨a, b, hab⟩ := hv; refine ⟨a - b, PiLp.ext fun i ↦ ?_⟩
    have hi := congrFun hab i.castSucc; fin_cases i <;> (simp at hi ⊢; linarith)
  obtain ⟨r₀, hr₀⟩ := hspan .o0; obtain ⟨r₁, hr₁⟩ := hspan .o1
  have hli := linearIndependent_pair_of_antipode hq_anti hnd (u := .o0) (v := .o1)
    (by decide) (by decide)
  have hrel : r₀ • q .o0 + (-r₁) • q .o1 = 0 := by rw [neg_smul, ← hr₀, ← hr₁, add_neg_cancel]
  have hr₀_zero : r₀ = 0 := by
    simpa using Fintype.linearIndependent_iff.mp hli ![r₀, -r₁]
      (by simpa [Fin.sum_univ_two] using hrel) 0
  have hw012 : !₂[w 0, w 1, w 2] = (0 : Vec3) := by rw [hr₀, hr₀_zero, zero_smul]
  have hw_eq : w = (w 3) • homVec3 0 := by
    ext i; fin_cases i
    · simpa using congrArg (fun x : Vec3 ↦ x 0) hw012
    · simpa using congrArg (fun x : Vec3 ↦ x 1) hw012
    · simpa using congrArg (fun x : Vec3 ↦ x 2) hw012
    · simp
  have hw3 : w 3 ≠ 0 := fun h3 ↦ hw (by rw [hw_eq, h3, zero_smul])
  rw [toProj3_eq_mk 0]; exact (Projectivization.mk_eq_mk_iff ℝ _ _ _ _).mpr
    ⟨Units.mk0 (w 3) hw3, by rw [Units.smul_def]; exact hw_eq.symm⟩
private lemma mem_joinLine_smul (g : PGL(4, ℝ)) {a b x : ℙ ℝ (Fin 4 → ℝ)}
    (hx : x ∈ Projectivization.joinLine a b) :
    g • x ∈ Projectivization.joinLine (g • a) (g • b) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  induction a using Projectivization.ind with | h va hva =>
  induction b using Projectivization.ind with | h vb hvb =>
  induction x using Projectivization.ind with | h vx hvx =>
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := DistribMulAction.toLinearEquiv ℝ (Fin 4 → ℝ) M
  rw [mk_mem_joinLine_iff] at hx; obtain ⟨ca, cb, hcomb⟩ := hx
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.PGL.mk_smul_mk,
    Projectivization.PGL.mk_smul_mk, mk_mem_joinLine_iff]
  exact ⟨ca, cb, show ca • T va + cb • T vb = T vx by rw [← hcomb, map_add, map_smul, map_smul]⟩
private lemma smul_mem_joinLine_iff (g : PGL(4, ℝ)) (a b x : ℙ ℝ (Fin 4 → ℝ)) :
    g • x ∈ Projectivization.joinLine (g • a) (g • b) ↔ x ∈ Projectivization.joinLine a b :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using mem_joinLine_smul g⁻¹ h, mem_joinLine_smul g⟩

/-- In any configuration `p` projectively equivalent to `stdIco` or `stellatedIco`, every antipodal
quadruple `{p u, p v, p u.antipode, p v.antipode}` is coplanar (`Kepler.tex:504`). -/
theorem coplanar_antipodal_quadruple_of_projectivelyEquiv_canonical
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hp : ProjectivelyEquiv p stdIco ∨ ProjectivelyEquiv p stellatedIco) (u v : IcoVertex) :
    Coplanar ℝ ({p u, p v, p u.antipode, p v.antipode} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have himg (f : IcoVertex → Vec3) : ({f u, f v, f u.antipode, f v.antipode} : Set Vec3) =
      f '' {u, v, u.antipode, v.antipode} := by ext; simp
  rcases hp with hpq | hpq
  · rw [himg p, hpq.coplanar_image_iff, ← himg stdIco]
    exact coplanar_antipodal_of_neg stdIco_antipode u v
  · rw [himg p, hpq.coplanar_image_iff, ← himg stellatedIco]
    exact coplanar_antipodal_of_neg stellatedIco_antipode u v

/-- In any configuration `p` projectively equivalent to `stdIco` or `stellatedIco`, antipodal
points remain distinct in `ℙ ℝ (Fin 4 → ℝ)` and all six projective lines joining antipodal pairs
concur in a unique projective point (`Kepler.tex:505`). -/
theorem existsUnique_antipodal_concurrency_of_projectivelyEquiv_canonical
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hp : ProjectivelyEquiv p stdIco ∨ ProjectivelyEquiv p stellatedIco) :
    (∀ v : IcoVertex, toProj3 (p v) ≠ toProj3 (p v.antipode)) ∧
      ∃! c : ℙ ℝ (Fin 4 → ℝ),
        ∀ v : IcoVertex,
          c ∈ Projectivization.joinLine (toProj3 (p v)) (toProj3 (p v.antipode)) := by
  have transfer {q : IcoVertex → Vec3} (hpq : ProjectivelyEquiv p q)
      (hq_anti : ∀ w, q w.antipode = -q w) (hnd : IsNondegenerate q) (hq_ne : ∀ w, q w ≠ 0) :
      (∀ v : IcoVertex, toProj3 (p v) ≠ toProj3 (p v.antipode)) ∧
        ∃! c : ℙ ℝ (Fin 4 → ℝ),
          ∀ v : IcoVertex,
            c ∈ Projectivization.joinLine (toProj3 (p v)) (toProj3 (p v.antipode)) := by
    obtain ⟨g, hg⟩ := (projectivelyEquiv_def q p).mp (projectivelyEquiv_symm hpq)
    refine ⟨fun v ↦ ?_, g • toProj3 0, fun v ↦ ?_, fun c hc ↦ ?_⟩
    · rw [← hg v, ← hg v.antipode]
      exact (MulAction.injective g).ne (toProj3_ne_antipode_of_ne_zero hq_anti (hq_ne v))
    · rw [← hg v, ← hg v.antipode, smul_mem_joinLine_iff]
      exact toProj3_zero_mem_joinLine_of_neg hq_anti v
    · have hc' : ∀ v : IcoVertex,
          g⁻¹ • c ∈ Projectivization.joinLine (toProj3 (q v)) (toProj3 (q v.antipode)) := by
        intro v; rw [← smul_mem_joinLine_iff g, smul_inv_smul, hg v, hg v.antipode]; exact hc v
      rw [← smul_inv_smul g c, unique_antipodal_center_of_antipode hq_anti hnd hc']
  rcases hp with hpq | hpq
  · exact transfer hpq stdIco_antipode isNondegenerate_stdIco
      (fun w hw ↦ by have h := norm_stdIco w; simp [hw] at h)
  · exact transfer hpq stellatedIco_antipode isNondegenerate_stellatedIco
      (fun w hw ↦ by have h := norm_stdIco w.trans; rw [← stellatedIco_apply, hw] at h; simp at h)

/-! ### 3. Euclidean Rotation of `stellatedIco` and the Linear Morph -/

/-- Exact rational proper orthogonal rotation of `ℝ³` in `goldenIco` coordinates. -/
noncomputable def goldenRot (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 * x 0 + 2 * x 1 - x 2) / 3, (-x 0 + 2 * x 1 + 2 * x 2) / 3,
    (2 * x 0 - x 1 + 2 * x 2) / 3]

/-- Definitional formula for `goldenRot`. -/
theorem goldenRot_apply (x : EuclideanSpace ℝ (Fin 3)) :
    goldenRot x = !₂[(2 * x 0 + 2 * x 1 - x 2) / 3, (-x 0 + 2 * x 1 + 2 * x 2) / 3,
      (2 * x 0 - x 1 + 2 * x 2) / 3] := by rfl

private lemma norm_goldenRot (x : Vec3) : ‖goldenRot x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, goldenRot_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- `goldenRot` packaged as a linear equivalence of `ℝ³`. -/
noncomputable def goldenRotEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := goldenRot
  map_add' x y := by ext i; fin_cases i <;> (simp [goldenRot]; ring)
  map_smul' r x := by ext i; fin_cases i <;> (simp [goldenRot]; ring)
  invFun y := !₂[(2 * y 0 - y 1 + 2 * y 2) / 3, (2 * y 0 + 2 * y 1 - y 2) / 3,
    (-y 0 + 2 * y 1 + 2 * y 2) / 3]
  left_inv x := by ext i; fin_cases i <;> (simp [goldenRot]; ring)
  right_inv y := by ext i; fin_cases i <;> (simp [goldenRot]; ring)

/-- Orthogonal linear equivalence on `stdIco` coordinates conjugate to `goldenRot` via
`goldenToStdEquiv`. -/
noncomputable def stdRotEquiv : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  goldenToStdEquiv.symm.trans (goldenRotEquiv.trans goldenToStdEquiv)

private lemma norm_sq_goldenToStdEquiv_symm (u : Vec3) :
    ‖goldenToStdEquiv.symm u‖ ^ 2 = (Real.goldenRatio + 2) * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, goldenToStdEquiv_symm_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hrt : √(Real.goldenRatio + 2) ^ 2 = Real.goldenRatio + 2 :=
    Real.sq_sqrt (by linarith [Real.goldenRatio_pos])
  linear_combination (u 1 * u 1) * hrt + (u 0 * u 0 + u 2 * u 2) * Real.goldenRatio_sq

/-- `stdRotEquiv` preserves Euclidean norms on `ℝ³`. -/
theorem norm_stdRotEquiv (x : EuclideanSpace ℝ (Fin 3)) : ‖stdRotEquiv x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hpos : (0 : ℝ) < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have hsymm : goldenToStdEquiv.symm (stdRotEquiv x) = goldenRot (goldenToStdEquiv.symm x) := by
    simp [stdRotEquiv, goldenRotEquiv]
  have h1 := norm_sq_goldenToStdEquiv_symm (stdRotEquiv x)
  rw [hsymm, norm_goldenRot, norm_sq_goldenToStdEquiv_symm] at h1
  exact (mul_left_cancel₀ hpos.ne' h1).symm

/-- Euclidean-rotated realization of `stellatedIco` (`G*`) used as the `t = 1` endpoint of the
linear morph (`Kepler.tex:507-509`). -/
noncomputable def rotStellatedIco (v : IcoVertex) : EuclideanSpace ℝ (Fin 3) :=
  stdRotEquiv (stellatedIco v)

/-- Definitional formula for `rotStellatedIco`. -/
theorem rotStellatedIco_apply (v : IcoVertex) :
    rotStellatedIco v = stdRotEquiv (stellatedIco v) := by rfl

/-- `rotStellatedIco` sends antipodal vertices to negatives. -/
@[simp]
theorem rotStellatedIco_antipode (v : IcoVertex) :
    rotStellatedIco v.antipode = -rotStellatedIco v := by
  rw [rotStellatedIco_apply, rotStellatedIco_apply, stellatedIco_antipode, map_neg]

private lemma rotStellatedIco_eq_golden (v : IcoVertex) :
    rotStellatedIco v = goldenToStdEquiv (goldenRot (goldenIco v.trans)) := by
  have hsymm : goldenToStdEquiv.symm (stellatedIco v) = goldenIco v.trans :=
    goldenToStdEquiv.injective
      (by rw [goldenToStdEquiv.apply_symm_apply, goldenToStdEquiv_goldenIco, stellatedIco_apply])
  change goldenToStdEquiv (goldenRot (goldenToStdEquiv.symm (stellatedIco v))) = _; rw [hsymm]

/-- `rotStellatedIco` is projectively equivalent to `stellatedIco` (via `stdRotEquiv`). -/
theorem projectivelyEquiv_stellatedIco_rotStellatedIco :
    ProjectivelyEquiv stellatedIco rotStellatedIco :=
  projectivelyEquiv_comp_affineEquiv stellatedIco stdRotEquiv.toAffineEquiv

/-- `rotStellatedIco` satisfies all 12 pentagonal coplanarities of `D`. -/
theorem isCoplanarRealization_rotStellatedIco : IsCoplanarRealization rotStellatedIco :=
  projectivelyEquiv_stellatedIco_rotStellatedIco.isCoplanarRealization_iff.mp
    isCoplanarRealization_stellatedIco

/-- `rotStellatedIco` satisfies the non-degeneracy conditions `ND`. -/
theorem isNondegenerate_rotStellatedIco : IsNondegenerate rotStellatedIco :=
  projectivelyEquiv_stellatedIco_rotStellatedIco.isNondegenerate_iff.mp
    isNondegenerate_stellatedIco

/-- `rotStellatedIco` satisfies matroid non-degeneracy (`IsMatroidRealization`). -/
theorem isMatroidRealization_rotStellatedIco : IsMatroidRealization rotStellatedIco := by
  rw [isMatroidRealization_iff]
  have hm := (isMatroidRealization_iff stellatedIco).mp isMatroidRealization_stellatedIco
  exact ⟨fun s hs ↦ mt
      (projectivelyEquiv_stellatedIco_rotStellatedIco.coplanar_image_iff s).mpr (hm.1 s hs),
    fun s hs ↦ mt
      (projectivelyEquiv_stellatedIco_rotStellatedIco.collinear_image_iff s).mpr (hm.2 s hs)⟩

/-- Linear morph `(1 - t) • stdIco v + t • rotStellatedIco v` from `stdIco` (`t = 0`) to
`rotStellatedIco` (`t = 1`) (`Kepler.tex:507-509`). -/
noncomputable def linearMorph (t : ℝ) (v : IcoVertex) : EuclideanSpace ℝ (Fin 3) :=
  (1 - t) • stdIco v + t • rotStellatedIco v

/-- Definitional formula for `linearMorph`. -/
theorem linearMorph_apply (t : ℝ) (v : IcoVertex) :
    linearMorph t v = (1 - t) • stdIco v + t • rotStellatedIco v := by rfl

/-- At `t = 0`, `linearMorph` starts at `stdIco`. -/
theorem linearMorph_zero : linearMorph 0 = stdIco := by ext v i; simp [linearMorph]

/-- At `t = 1`, `linearMorph` reaches `rotStellatedIco`. -/
theorem linearMorph_one : linearMorph 1 = rotStellatedIco := by ext v i; simp [linearMorph]

/-- `linearMorph t` preserves antipodal central symmetry `p(-v) = -p(v)` for every `t : ℝ`. -/
@[simp]
theorem linearMorph_antipode (t : ℝ) (v : IcoVertex) :
    linearMorph t v.antipode = -linearMorph t v := by
  ext i; simp only [linearMorph, stdIco_antipode, rotStellatedIco_antipode, PiLp.add_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

/-! ### 4. Injectivity, Parallel Opposite Edges, and Distortion of All 12 Pentagons -/

private abbrev ZPhi := ℤ × ℤ
private noncomputable def evalZPhi (z : ZPhi) : ℝ := (z.1 : ℝ) + (z.2 : ℝ) * Real.goldenRatio
private def zphiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
private def zphiSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
private def zphiScale (c : ℤ) (x : ZPhi) : ZPhi := (c * x.1, c * x.2)
private def zphiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
private lemma evalZPhi_add (x y : ZPhi) : evalZPhi (zphiAdd x y) = evalZPhi x + evalZPhi y := by
  simp only [evalZPhi, zphiAdd, Int.cast_add]; ring
private lemma evalZPhi_sub (x y : ZPhi) : evalZPhi (zphiSub x y) = evalZPhi x - evalZPhi y := by
  simp only [evalZPhi, zphiSub, Int.cast_sub]; ring
private lemma evalZPhi_scale (c : ℤ) (x : ZPhi) :
    evalZPhi (zphiScale c x) = (c : ℝ) * evalZPhi x := by
  simp only [evalZPhi, zphiScale, Int.cast_mul]; ring
private lemma evalZPhi_mul (x y : ZPhi) : evalZPhi (zphiMul x y) = evalZPhi x * evalZPhi y := by
  simp only [evalZPhi, zphiMul, Int.cast_add, Int.cast_mul]
  linear_combination (x.2 * y.2 : ℝ) * Real.goldenRatio_sq.symm
private lemma evalZPhi_eq_zero_iff {z : ZPhi} : evalZPhi z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; refine ⟨fun h ↦ ?_, ?_⟩
  · simp only [evalZPhi] at h
    have hb : b = 0 := by
      by_contra hb; have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      exact Real.goldenRatio_irrational.ne_rational (-a) b
        (by rw [eq_div_iff hb']; push_cast; linear_combination h)
    subst hb; simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact Prod.ext h rfl
  · rintro ⟨rfl, rfl⟩; simp [evalZPhi]
private lemma evalZPhi_decomp (z : ZPhi) :
    evalZPhi z = (2 - Real.goldenRatio) * ((z.1 + z.2 : ℤ) : ℝ) +
      (Real.goldenRatio - 1) * ((z.1 + 2 * z.2 : ℤ) : ℝ) := by
  simp only [evalZPhi, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
private lemma evalZPhi_pos_of_bounds {z : ZPhi} (h1 : 0 < z.1 + z.2) (h2 : 0 < z.1 + 2 * z.2) :
    0 < evalZPhi z := by
  rw [evalZPhi_decomp]; nlinarith [Int.cast_pos (R := ℝ).mpr h1, Int.cast_pos (R := ℝ).mpr h2,
    Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
private lemma evalZPhi_neg_of_bounds {z : ZPhi} (h1 : z.1 + z.2 < 0) (h2 : z.1 + 2 * z.2 < 0) :
    evalZPhi z < 0 := by
  rw [evalZPhi_decomp]; nlinarith [Int.cast_lt_zero (R := ℝ).mpr h1,
    Int.cast_lt_zero (R := ℝ).mpr h2, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
private def goldenZPhi : IcoVertex → Fin 3 → ZPhi
  | .o0 => ![(0, 0), (1, 0), (0, 1)] | .u0 => ![(0, 0), (-1, 0), (0, -1)]
  | .o1 => ![(0, 0), (-1, 0), (0, 1)] | .u1 => ![(0, 0), (1, 0), (0, -1)]
  | .o2 => ![(0, 1), (0, 0), (1, 0)] | .u2 => ![(0, -1), (0, 0), (-1, 0)]
  | .o3 => ![(1, 0), (0, 1), (0, 0)] | .u3 => ![(-1, 0), (0, -1), (0, 0)]
  | .o4 => ![(-1, 0), (0, 1), (0, 0)] | .u4 => ![(1, 0), (0, -1), (0, 0)]
  | .o5 => ![(0, -1), (0, 0), (1, 0)] | .u5 => ![(0, 1), (0, 0), (-1, 0)]
private lemma evalZPhi_goldenZPhi (v : IcoVertex) (i : Fin 3) :
    evalZPhi (goldenZPhi v i) = goldenIco v i := by
  have hu (w : IcoVertex) (hw : evalZPhi (goldenZPhi w i) = goldenIco w i) :
      evalZPhi (goldenZPhi w.antipode i) = goldenIco w.antipode i := by
    have hneg : goldenZPhi w.antipode i = zphiScale (-1) (goldenZPhi w i) := by
      cases w <;> fin_cases i <;> rfl
    rw [hneg, evalZPhi_scale, hw, goldenIco_antipode, PiLp.neg_apply]; push_cast; ring
  cases v with
  | o0 | o1 | o2 | o3 | o4 | o5 => fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl)
  | u0 => exact hu .o0 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
  | u1 => exact hu .o1 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
  | u2 => exact hu .o2 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
  | u3 => exact hu .o3 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
  | u4 => exact hu .o4 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
  | u5 => exact hu .o5 (by fin_cases i <;> (simp [goldenZPhi, evalZPhi]; rfl))
private def aZ (v : IcoVertex) (i : Fin 3) : ZPhi := zphiScale 3 (goldenZPhi v i)
private def bZ (v : IcoVertex) : Fin 3 → ZPhi
  | 0 => zphiSub (zphiAdd (zphiScale 2 (goldenZPhi v.trans 0))
      (zphiScale 2 (goldenZPhi v.trans 1))) (goldenZPhi v.trans 2)
  | 1 => zphiAdd (zphiAdd (zphiScale (-1) (goldenZPhi v.trans 0))
      (zphiScale 2 (goldenZPhi v.trans 1))) (zphiScale 2 (goldenZPhi v.trans 2))
  | 2 => zphiAdd (zphiSub (zphiScale 2 (goldenZPhi v.trans 0))
      (goldenZPhi v.trans 1)) (zphiScale 2 (goldenZPhi v.trans 2))
private lemma evalZPhi_aZ (v : IcoVertex) (i : Fin 3) :
    evalZPhi (aZ v i) = 3 * goldenIco v i := by
  rw [aZ, evalZPhi_scale, evalZPhi_goldenZPhi]; norm_num
private lemma evalZPhi_bZ (v : IcoVertex) (i : Fin 3) :
    evalZPhi (bZ v i) = 3 * goldenRot (goldenIco v.trans) i := by
  fin_cases i
  · change evalZPhi (bZ v 0) = 3 * goldenRot (goldenIco v.trans) 0
    simp only [bZ, goldenRot, evalZPhi_add, evalZPhi_sub, evalZPhi_scale, evalZPhi_goldenZPhi,
      Matrix.cons_val_zero]; push_cast; ring
  · change evalZPhi (bZ v 1) = 3 * goldenRot (goldenIco v.trans) 1
    simp only [bZ, goldenRot, evalZPhi_add, evalZPhi_scale, evalZPhi_goldenZPhi,
      Matrix.cons_val_one, Matrix.cons_val_zero]; push_cast; ring
  · change evalZPhi (bZ v 2) = 3 * goldenRot (goldenIco v.trans) 2
    have h2 : goldenRot (goldenIco v.trans) 2 =
        (2 * goldenIco v.trans 0 - goldenIco v.trans 1 + 2 * goldenIco v.trans 2) / 3 := by
      simp [goldenRot]
    rw [h2]; simp only [bZ, evalZPhi_add, evalZPhi_sub, evalZPhi_scale, evalZPhi_goldenZPhi]
    push_cast; ring
private noncomputable def goldenMorph (t : ℝ) (v : IcoVertex) : Vec3 :=
  (1 - t) • goldenIco v + t • goldenRot (goldenIco v.trans)
private lemma goldenToStdEquiv_goldenMorph (t : ℝ) (v : IcoVertex) :
    goldenToStdEquiv (goldenMorph t v) = linearMorph t v := by
  simp only [goldenMorph, linearMorph, map_add, map_smul, goldenToStdEquiv_goldenIco,
    rotStellatedIco_eq_golden]
private lemma three_mul_goldenMorph (t : ℝ) (v : IcoVertex) (i : Fin 3) :
    3 * goldenMorph t v i = (1 - t) * evalZPhi (aZ v i) + t * evalZPhi (bZ v i) := by
  simp only [goldenMorph, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, evalZPhi_aZ, evalZPhi_bZ]
  ring
private def zphiVecSub (x y : Fin 3 → ZPhi) (i : Fin 3) : ZPhi := zphiSub (x i) (y i)
private def zphiCrossVec (u v : Fin 3 → ZPhi) : Fin 3 → ZPhi
  | 0 => zphiSub (zphiMul (u 1) (v 2)) (zphiMul (u 2) (v 1))
  | 1 => zphiSub (zphiMul (u 2) (v 0)) (zphiMul (u 0) (v 2))
  | 2 => zphiSub (zphiMul (u 0) (v 1)) (zphiMul (u 1) (v 0))
private lemma diff_cross_nonzero_bool :
    ∀ u v : IcoVertex,
      ((u == v) ||
        (zphiCrossVec (zphiVecSub (aZ u) (aZ v)) (zphiVecSub (bZ u) (bZ v)) 0 != (0, 0)) ||
        (zphiCrossVec (zphiVecSub (aZ u) (aZ v)) (zphiVecSub (bZ u) (bZ v)) 1 != (0, 0)) ||
        (zphiCrossVec (zphiVecSub (aZ u) (aZ v)) (zphiVecSub (bZ u) (bZ v)) 2 != (0, 0))) =
        true := by intro u; cases u <;> decide

/-- Throughout `t ∈ [0, 1]`, `linearMorph t` maps distinct vertices of `IcoVertex` to distinct
points of `ℝ³`. -/
theorem linearMorph_injective {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (linearMorph t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [linearMorph_zero]; exact stdIco_injective
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [linearMorph_one]; exact stdRotEquiv.injective.comp stellatedIco_injective
  have hs : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  intro u v huv; by_contra hne
  have hgm : goldenMorph t u = goldenMorph t v := goldenToStdEquiv.injective
    (by rw [goldenToStdEquiv_goldenMorph, goldenToStdEquiv_goldenMorph, huv])
  let da := zphiVecSub (aZ u) (aZ v); let db := zphiVecSub (bZ u) (bZ v)
  have hd (i : Fin 3) : (1 - t) * evalZPhi (da i) + t * evalZPhi (db i) = 0 := by
    have hi : 3 * goldenMorph t u i - 3 * goldenMorph t v i = 0 := by
      rw [congrArg (fun x : Vec3 ↦ x i) hgm, sub_self]
    rw [three_mul_goldenMorph, three_mul_goldenMorph] at hi
    simp only [da, db, zphiVecSub, evalZPhi_sub]; linarith
  have hcr0 : zphiCrossVec da db 0 = (0, 0) := evalZPhi_eq_zero_iff.mp <|
    (mul_eq_zero.mp (show (1 - t) * evalZPhi (zphiCrossVec da db 0) = 0 by
      simp only [zphiCrossVec, evalZPhi_sub, evalZPhi_mul]
      linear_combination evalZPhi (db 2) * hd 1 - evalZPhi (db 1) * hd 2)).resolve_left hs
  have hcr1 : zphiCrossVec da db 1 = (0, 0) := evalZPhi_eq_zero_iff.mp <|
    (mul_eq_zero.mp (show (1 - t) * evalZPhi (zphiCrossVec da db 1) = 0 by
      simp only [zphiCrossVec, evalZPhi_sub, evalZPhi_mul]
      linear_combination evalZPhi (db 0) * hd 2 - evalZPhi (db 2) * hd 0)).resolve_left hs
  have hcr2 : zphiCrossVec da db 2 = (0, 0) := evalZPhi_eq_zero_iff.mp <|
    (mul_eq_zero.mp (show (1 - t) * evalZPhi (zphiCrossVec da db 2) = 0 by
      simp only [zphiCrossVec, evalZPhi_sub, evalZPhi_mul]
      linear_combination evalZPhi (db 1) * hd 0 - evalZPhi (db 0) * hd 1)).resolve_left hs
  have hb := diff_cross_nonzero_bool u v; simp [da, db, hne, hcr0, hcr1, hcr2] at hb

/-- Throughout `t ∈ [0, 1]`, no vertex of `linearMorph t` passes through the origin `0`. -/
theorem linearMorph_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : IcoVertex) :
    linearMorph t v ≠ 0 := fun h0 ↦
  antipode_ne_self v (linearMorph_injective ht (by rw [linearMorph_antipode, h0, neg_zero]))

/-- Opposite directed edges along `linearMorph t` have opposite displacement vectors. -/
theorem linearMorph_opposite_edge_sub (t : ℝ) (u v : IcoVertex) :
    linearMorph t u.antipode - linearMorph t v.antipode =
      -(linearMorph t u - linearMorph t v) := by
  rw [linearMorph_antipode, linearMorph_antipode]; abel

open scoped Pointwise in
private lemma neg_pair_vsub_subset (a b : Vec3) :
    ({-a, -b} : Set Vec3) -ᵥ {-a, -b} ⊆ ({a, b} : Set Vec3) -ᵥ {a, b} := by
  rintro _ ⟨x, rfl | rfl, y, rfl | rfl, rfl⟩
  · exact ⟨a, Or.inl rfl, a, Or.inl rfl, by simp [vsub_eq_sub]⟩
  · exact ⟨b, Or.inr rfl, a, Or.inl rfl, by simp [vsub_eq_sub]; abel⟩
  · exact ⟨a, Or.inl rfl, b, Or.inr rfl, by simp [vsub_eq_sub]; abel⟩
  · exact ⟨b, Or.inr rfl, b, Or.inr rfl, by simp [vsub_eq_sub]⟩

open scoped Pointwise in
/-- For every `t : ℝ` and all `u, v : IcoVertex`, the affine span of `{u, v}` under
`linearMorph t` is parallel to the affine span of `{u.antipode, v.antipode}` (`Kepler.tex:509`). -/
theorem linearMorph_opposite_edges_parallel (t : ℝ) (u v : IcoVertex) :
    affineSpan ℝ ({linearMorph t u, linearMorph t v} : Set (EuclideanSpace ℝ (Fin 3))) ∥
      affineSpan ℝ ({linearMorph t u.antipode, linearMorph t v.antipode} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [AffineSubspace.affineSpan_parallel_iff_vectorSpan_eq_and_eq_empty_iff_eq_empty]
  refine ⟨?_, by simp [(Set.insert_nonempty _ _).ne_empty]⟩
  rw [linearMorph_antipode, linearMorph_antipode, vectorSpan_def, vectorSpan_def]
  congr 1; refine Set.Subset.antisymm ?_ (neg_pair_vsub_subset _ _)
  simpa only [neg_neg] using neg_pair_vsub_subset (-linearMorph t u) (-linearMorph t v)

/-- Throughout the linear morph, every antipodal quadruple remains coplanar. -/
theorem coplanar_antipodal_quadruple_linearMorph (t : ℝ) (u v : IcoVertex) :
    Coplanar ℝ
      ({linearMorph t u, linearMorph t v, linearMorph t u.antipode, linearMorph t v.antipode} :
        Set (EuclideanSpace ℝ (Fin 3))) :=
  coplanar_antipodal_of_neg (linearMorph_antipode t) u v

/-- Throughout `t ∈ [0, 1]`, antipodal vertex pairs under `linearMorph t` remain projectively
distinct and their projective join lines all concur at `toProj3 0`. -/
theorem antipodal_concurrency_linearMorph {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : IcoVertex) :
    toProj3 (linearMorph t v) ≠ toProj3 (linearMorph t v.antipode) ∧
      toProj3 0 ∈ Projectivization.joinLine
        (toProj3 (linearMorph t v)) (toProj3 (linearMorph t v.antipode)) :=
  ⟨toProj3_ne_antipode_of_ne_zero (linearMorph_antipode t) (linearMorph_ne_zero ht v),
    toProj3_zero_mem_joinLine_of_neg (linearMorph_antipode t) v⟩

private def det3Real (u₁ u₂ u₃ : Vec3) : ℝ :=
  u₁ 0 * (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) - u₁ 1 * (u₂ 0 * u₃ 2 - u₂ 2 * u₃ 0) +
    u₁ 2 * (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0)
private lemma det3Real_smul_three (u₁ u₂ u₃ : Vec3) :
    det3Real ((3 : ℝ) • u₁) ((3 : ℝ) • u₂) ((3 : ℝ) • u₃) = 27 * det3Real u₁ u₂ u₃ := by
  simp only [det3Real, PiLp.smul_apply, smul_eq_mul]; ring
private lemma det3Real_eq_zero_of_coplanar {x y z w : Vec3}
    (hcop : Coplanar ℝ ({x, y, z, w} : Set Vec3)) :
    det3Real (y - x) (z - x) (w - x) = 0 := by
  by_contra hd; set u₁ := y - x; set u₂ := z - x; set u₃ := w - x
  have hli : LinearIndependent ℝ ![u₁, u₂, u₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_three] at hg
    have hi (j : Fin 3) : g 0 * u₁ j + g 1 * u₂ j + g 2 * u₃ j = 0 := by
      simpa using congrArg (fun v : Vec3 ↦ v j) hg
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
    have hg0 : g 0 = 0 := (mul_eq_zero.mp (show g 0 * det3Real u₁ u₂ u₃ = 0 by
      dsimp only [det3Real]; linear_combination (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) * h0 -
        (u₂ 0 * u₃ 2 - u₂ 2 * u₃ 0) * h1 + (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0) * h2)).resolve_right hd
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (show g 1 * det3Real u₁ u₂ u₃ = 0 by
      dsimp only [det3Real]; linear_combination -(u₁ 1 * u₃ 2 - u₁ 2 * u₃ 1) * h0 +
        (u₁ 0 * u₃ 2 - u₁ 2 * u₃ 0) * h1 - (u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0) * h2)).resolve_right hd
    have hg2 : g 2 = 0 := (mul_eq_zero.mp (show g 2 * det3Real u₁ u₂ u₃ = 0 by
      dsimp only [det3Real]; linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * h0 -
        (u₁ 0 * u₂ 2 - u₁ 2 * u₂ 0) * h1 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * h2)).resolve_right hd
    intro i; fin_cases i <;> assumption
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u₁, u₂, u₃])) = 3 := by
    simpa using finrank_span_eq_card hli
  have hsub : Submodule.span ℝ (Set.range ![u₁, u₂, u₃]) ≤ vectorSpan ℝ {x, y, z, w} := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;>
      exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hle := Submodule.finrank_mono hsub; have hle2 := hcop.finrank_le_two; omega
private def zphiDet3 (u v w : Fin 3 → ZPhi) : ZPhi :=
  let cr := zphiCrossVec v w
  zphiAdd (zphiAdd (zphiMul (u 0) (cr 0)) (zphiMul (u 1) (cr 1))) (zphiMul (u 2) (cr 2))
private lemma evalZPhi_zphiDet3 (u v w : Fin 3 → ZPhi) :
    evalZPhi (zphiDet3 u v w) =
      evalZPhi (u 0) * (evalZPhi (v 1) * evalZPhi (w 2) - evalZPhi (v 2) * evalZPhi (w 1)) -
        evalZPhi (u 1) * (evalZPhi (v 0) * evalZPhi (w 2) - evalZPhi (v 2) * evalZPhi (w 0)) +
        evalZPhi (u 2) * (evalZPhi (v 0) * evalZPhi (w 1) - evalZPhi (v 1) * evalZPhi (w 0)) := by
  simp only [zphiDet3, zphiCrossVec, evalZPhi_add, evalZPhi_sub, evalZPhi_mul]; ring
private def pentQuadIdx : Fin 12 → Fin 4 → Fin 5
  | 0 => ![0, 2, 3, 4] | 4 | 6 | 11 => ![0, 1, 2, 4]
  | 8 | 10 => ![0, 1, 3, 4] | _ => ![0, 1, 2, 3]
private def pentCoeffs (k : Fin 12) : ZPhi × ZPhi × ZPhi × ZPhi :=
  let idx := pentQuadIdx k
  let v0 := pentagonTuple k (idx 0); let v1 := pentagonTuple k (idx 1)
  let v2 := pentagonTuple k (idx 2); let v3 := pentagonTuple k (idx 3)
  let A1 := zphiVecSub (aZ v1) (aZ v0); let A2 := zphiVecSub (aZ v2) (aZ v0)
  let A3 := zphiVecSub (aZ v3) (aZ v0); let B1 := zphiVecSub (bZ v1) (bZ v0)
  let B2 := zphiVecSub (bZ v2) (bZ v0); let B3 := zphiVecSub (bZ v3) (bZ v0)
  (zphiDet3 A1 A2 A3,
   zphiAdd (zphiAdd (zphiDet3 B1 A2 A3) (zphiDet3 A1 B2 A3)) (zphiDet3 A1 A2 B3),
   zphiAdd (zphiAdd (zphiDet3 A1 B2 B3) (zphiDet3 B1 A2 B3)) (zphiDet3 B1 B2 A3),
   zphiDet3 B1 B2 B3)
private def sameStrictSignBool (x y : ZPhi) : Bool :=
  (decide (0 < x.1 + x.2) && decide (0 < x.1 + 2 * x.2) &&
    decide (0 < y.1 + y.2) && decide (0 < y.1 + 2 * y.2)) ||
  (decide (x.1 + x.2 < 0) && decide (x.1 + 2 * x.2 < 0) &&
    decide (y.1 + y.2 < 0) && decide (y.1 + 2 * y.2 < 0))
private lemma pentCoeffs_spec (k : Fin 12) :
    (pentCoeffs k).1 = (0, 0) ∧ (pentCoeffs k).2.2.2 = (0, 0) ∧
      sameStrictSignBool (pentCoeffs k).2.1 (pentCoeffs k).2.2.1 = true := by
  revert k; decide

/-- For every interior parameter `t ∈ (0, 1)`, all 12 combinatorial pentagons of `D` fail to be
coplanar along `linearMorph t`, establishing that the forced antipodal coplanarities and parallel
opposite edges do not conversely imply the pentagonal coplanarities (`Kepler.tex:507-510`). -/
theorem not_coplanar_pentagon_linearMorph {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (k : Fin 12) :
    ¬ Coplanar ℝ (Set.range (linearMorph t ∘ pentagonTuple k)) := by
  intro hcop
  have hpe : ProjectivelyEquiv (goldenMorph t) (linearMorph t) := by
    have hfun : goldenToStdEquiv.toAffineEquiv ∘ goldenMorph t = linearMorph t := by
      ext v : 1; exact goldenToStdEquiv_goldenMorph t v
    exact hfun ▸ projectivelyEquiv_comp_affineEquiv (goldenMorph t) goldenToStdEquiv.toAffineEquiv
  rw [Set.range_comp (linearMorph t), ← hpe.coplanar_image_iff] at hcop
  let idx := pentQuadIdx k
  let v0 := pentagonTuple k (idx 0); let v1 := pentagonTuple k (idx 1)
  let v2 := pentagonTuple k (idx 2); let v3 := pentagonTuple k (idx 3)
  have hcop4 : Coplanar ℝ
      ({goldenMorph t v0, goldenMorph t v1, goldenMorph t v2, goldenMorph t v3} : Set Vec3) :=
    hcop.subset (by rintro _ (rfl | rfl | rfl | rfl) <;> exact ⟨_, ⟨_, rfl⟩, rfl⟩)
  have hdet0 := det3Real_eq_zero_of_coplanar hcop4
  have hdet27 : det3Real ((3 : ℝ) • (goldenMorph t v1 - goldenMorph t v0))
      ((3 : ℝ) • (goldenMorph t v2 - goldenMorph t v0))
      ((3 : ℝ) • (goldenMorph t v3 - goldenMorph t v0)) = 0 := by
    rw [det3Real_smul_three, hdet0, mul_zero]
  have hd (w : IcoVertex) (i : Fin 3) : ((3 : ℝ) • (goldenMorph t w - goldenMorph t v0)) i =
      (1 - t) * evalZPhi (zphiVecSub (aZ w) (aZ v0) i) +
        t * evalZPhi (zphiVecSub (bZ w) (bZ v0) i) := by
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub, three_mul_goldenMorph,
      three_mul_goldenMorph]
    simp only [zphiVecSub, evalZPhi_sub]; ring
  have hexpand : det3Real ((3 : ℝ) • (goldenMorph t v1 - goldenMorph t v0))
      ((3 : ℝ) • (goldenMorph t v2 - goldenMorph t v0))
      ((3 : ℝ) • (goldenMorph t v3 - goldenMorph t v0)) =
      (1 - t) ^ 3 * evalZPhi (pentCoeffs k).1 +
        (1 - t) ^ 2 * t * evalZPhi (pentCoeffs k).2.1 +
        (1 - t) * t ^ 2 * evalZPhi (pentCoeffs k).2.2.1 +
        t ^ 3 * evalZPhi (pentCoeffs k).2.2.2 := by
    dsimp only [det3Real]
    rw [hd v1 0, hd v1 1, hd v1 2, hd v2 0, hd v2 1, hd v2 2, hd v3 0, hd v3 1, hd v3 2]
    simp only [pentCoeffs, evalZPhi_add, evalZPhi_zphiDet3, idx, v0, v1, v2, v3]; ring
  obtain ⟨hc30, hc03, hsign⟩ := pentCoeffs_spec k
  rw [hexpand, evalZPhi_eq_zero_iff.mpr hc30, evalZPhi_eq_zero_iff.mpr hc03] at hdet27
  have hquad : (1 - t) * t *
      ((1 - t) * evalZPhi (pentCoeffs k).2.1 + t * evalZPhi (pentCoeffs k).2.2.1) = 0 := by
    linarith
  have ht0 : 0 < t := ht.1; have hs0 : 0 < 1 - t := sub_pos.mpr ht.2
  simp only [sameStrictSignBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsign
  rcases hsign with ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩ | ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩
  · have hx := evalZPhi_pos_of_bounds hx1 hx2; have hy := evalZPhi_pos_of_bounds hy1 hy2
    nlinarith [mul_pos hs0 ht0, mul_pos hs0 hx, mul_pos ht0 hy]
  · have hx := evalZPhi_neg_of_bounds hx1 hx2; have hy := evalZPhi_neg_of_bounds hy1 hy2
    nlinarith [mul_pos hs0 ht0, mul_neg_of_pos_of_neg hs0 hx, mul_neg_of_pos_of_neg ht0 hy]

/-! ### 4. Unconditional Antipodal Incidences for Arbitrary Realizations of `D` -/

/-- In every non-degenerate coplanar realization of `D`, all 15 antipodal quadruples (and hence
all pairs of opposite icosahedron edges) are coplanar (`Kepler.tex:504-505`). -/
theorem coplanar_antipodal_quadruple_of_realization {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) (u v : IcoVertex) :
    Coplanar ℝ ({p u, p v, p u.antipode, p v.antipode} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hp : ProjectivelyEquiv p stdIco ∨ ProjectivelyEquiv p stellatedIco :=
    (realization_projectivelyEquiv_stdIco_or_stellatedIco hc hnd).imp And.left And.left
  exact coplanar_antipodal_quadruple_of_projectivelyEquiv_canonical hp u v

/-- In every non-degenerate coplanar realization of `D`, the six projective join lines connecting
antipodal vertex pairs are well-defined lines meeting in a unique projective point
(`Kepler.tex:505-506`). -/
theorem existsUnique_antipodal_concurrency_of_realization
    {p : IcoVertex → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoplanarRealization p) (hnd : IsNondegenerate p) :
    (∀ v : IcoVertex, toProj3 (p v) ≠ toProj3 (p v.antipode)) ∧
      ∃! c : ℙ ℝ (Fin 4 → ℝ),
        ∀ v : IcoVertex, c ∈ Projectivization.joinLine (toProj3 (p v)) (toProj3 (p v.antipode)) :=
  existsUnique_antipodal_concurrency_of_projectivelyEquiv_canonical
    ((realization_projectivelyEquiv_stdIco_or_stellatedIco hc hnd).imp And.left And.left)

end Papers.arxiv_2603_19827

end
