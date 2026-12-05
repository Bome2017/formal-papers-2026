module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Harlander, Maizie Quatrone, "Circuit
   Decomposition for Triangulations of Surfaces", arXiv:2609.02701v1,
   https://arxiv.org/abs/2609.02701v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2609_02701.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Edge Labelings, Weak Labelings, and $2$-Circuit Decompositions

Formalization of Section 3 of Jens Harlander and Maizie Quatrone,
*Circuit Decompositions for Triangulations of Surfaces* (`arXiv:2609.02701`), under standard Lean
axioms: surface labelings (Def. 2), weak surface labelings (Def. 3), promotion and bijection
(Thm. 3), labeling count and non-orientable uniqueness (Lem. 1), closed path labelings (Def. 4,
Lem. 2), unique $2$-circuits (Lem. 3), and $2$-circuit decompositions (Thm. 4).
-/

public section
namespace Papers.arxiv_2609_02701
open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Undirected Edges, Surface Labelings (Def. 2), and Weak Labelings (Def. 3) -/
section LabelDefs
variable {ι : Type*} {K : AbstractSimplicialComplex ι}
/-- Predicate expressing that an unordered pair `e : Sym2 ι` is an undirected edge of `K`. -/
def IsEdge (K : AbstractSimplicialComplex ι) (e : Sym2 ι) : Prop :=
  ∃ u v : ι, e = s(u, v) ∧ K.oneSkeleton.Adj u v
theorem isEdge_def (K : AbstractSimplicialComplex ι) (e : Sym2 ι) :
    IsEdge K e ↔ ∃ u v : ι, e = s(u, v) ∧ K.oneSkeleton.Adj u v := by rfl
theorem isEdge_iff {e : Sym2 ι} :
    IsEdge K e ↔ ∃ u v : ι, e = s(u, v) ∧ K.oneSkeleton.Adj u v := by rfl
@[simp, grind =] theorem isEdge_sym2_iff {u v : ι} : IsEdge K s(u, v) ↔ K.oneSkeleton.Adj u v :=
  ⟨fun ⟨_, _, hab, hadj⟩ ↦ (Sym2.eq_iff.mp hab).elim
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj) (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj.symm), fun h ↦ ⟨u, v, rfl, h⟩⟩
/-- A cyclic enumeration `c : Fin m → ι` of `K.vertexLink v` (without a chosen orientation). -/
def IsLinkCycleEnum (K : AbstractSimplicialComplex ι) (v : ι) {m : ℕ} (_hm : 3 ≤ m)
    (c : Fin m → ι) : Prop :=
  Function.Injective c ∧ (K.vertexLink v).vertices = Set.range c ∧
    ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j
theorem isLinkCycleEnum_def (K : AbstractSimplicialComplex ι) (v : ι) {m : ℕ} (hm : 3 ≤ m)
    (c : Fin m → ι) :
    IsLinkCycleEnum K v hm c ↔ Function.Injective c ∧ (K.vertexLink v).vertices = Set.range c ∧
      ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j := by rfl
@[simp, grind =] theorem isLinkCycleEnum_iff {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} :
    IsLinkCycleEnum K v hm c ↔ Function.Injective c ∧ (K.vertexLink v).vertices = Set.range c ∧
      ∀ i j, (K.vertexLink v).oneSkeleton.Adj (c i) (c j) ↔ cycAdj m i j := by rfl
theorem IsOrientedLinkEnum.isLinkCycleEnum {o : ι → ι → ι → Bool} {v : ι} {m : ℕ} {hm : 3 ≤ m}
    {c : Fin m → ι} (hc : IsOrientedLinkEnum K o v hm c) : IsLinkCycleEnum K v hm c :=
  let ⟨h1, h2, h3, _⟩ := isOrientedLinkEnum_iff.mp hc; ⟨h1, h2, h3⟩
theorem exists_isLinkCycleEnum (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    ∃ c : Fin (K.vertexLink v).vertices.ncard → ι,
      IsLinkCycleEnum K v
        (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices c :=
  let ⟨c, h1, h2, h3⟩ := (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).exists_cyclic_enum
  ⟨c, h1, h2, h3⟩
theorem IsLinkCycleEnum.card_eq {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsLinkCycleEnum K v hm c) : m = (K.vertexLink v).vertices.ncard := by
  rw [hc.2.1, Set.ncard_range_of_injective hc.1, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem IsLinkCycleEnum.three_dvd (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsLinkCycleEnum K v hm c) : 3 ∣ m := by
  rw [hc.card_eq, ← valency_two_eq_ncard_vertexLink hK v]; exact isDivisibleInDim_iff.mp hdiv v
theorem IsLinkCycleEnum.adj_vert {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsLinkCycleEnum K v hm c) (i : Fin m) : K.oneSkeleton.Adj v (c i) :=
  mem_vertices_vertexLink_iff.mp (hc.2.1 ▸ Set.mem_range_self i)
/-- **Definition 2** (`main.tex`, lines 144--148):
A **surface labeling** on an oriented triangulation `(K, o)` is a function `lam : Sym2 ι → ZMod 3`
whose incident edge labels at every vertex `v` advance by `+1` modulo `3` along every positively
oriented cyclic link enumeration `c : Fin m → ι`. -/
def IsSurfaceLabeling (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    (lam : Sym2 ι → ZMod 3) : Prop :=
  ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o v hm c →
    ∃ a : ZMod 3, ∀ i : Fin m, lam s(v, c i) = a + (i.val : ZMod 3)
theorem isSurfaceLabeling_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool)
    (lam : Sym2 ι → ZMod 3) :
    IsSurfaceLabeling K o lam ↔ ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι),
      IsOrientedLinkEnum K o v hm c →
        ∃ a : ZMod 3, ∀ i : Fin m, lam s(v, c i) = a + (i.val : ZMod 3) := by rfl
@[simp, grind =] theorem isSurfaceLabeling_iff {o : ι → ι → ι → Bool} {lam : Sym2 ι → ZMod 3} :
    IsSurfaceLabeling K o lam ↔ ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι),
      IsOrientedLinkEnum K o v hm c →
        ∃ a : ZMod 3, ∀ i : Fin m, lam s(v, c i) = a + (i.val : ZMod 3) := by rfl
/-- **Definition 3** (`main.tex`, lines 152--156):
A **weak surface labeling** on `K` is a function `lam : Sym2 ι → ZMod 3` taking values in `{0, 1}`
on edges of `K` such that along every cyclic link enumeration `c` at every vertex `v`, the
`0`-labeled incident edges form a single residue class modulo `3`. -/
def IsWeakSurfaceLabeling (K : AbstractSimplicialComplex ι) (lam : Sym2 ι → ZMod 3) : Prop :=
  (∀ e : Sym2 ι, IsEdge K e → lam e = 0 ∨ lam e = 1) ∧
    ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K v hm c →
      ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val
theorem isWeakSurfaceLabeling_def (K : AbstractSimplicialComplex ι) (lam : Sym2 ι → ZMod 3) :
    IsWeakSurfaceLabeling K lam ↔ (∀ e : Sym2 ι, IsEdge K e → lam e = 0 ∨ lam e = 1) ∧
      ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K v hm c →
        ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val := by rfl
@[simp, grind =] theorem isWeakSurfaceLabeling_iff {lam : Sym2 ι → ZMod 3} :
    IsWeakSurfaceLabeling K lam ↔ (∀ e : Sym2 ι, IsEdge K e → lam e = 0 ∨ lam e = 1) ∧
      ∀ (v : ι) {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K v hm c →
        ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val := by rfl
/-- Collapsing `2 ↦ 1` maps a surface labeling to a weak surface labeling. -/
def toWeakLabeling (lam : Sym2 ι → ZMod 3) : Sym2 ι → ZMod 3 :=
  fun e ↦ if lam e = 2 then 1 else lam e
theorem toWeakLabeling_def (lam : Sym2 ι → ZMod 3) :
    toWeakLabeling lam = fun e ↦ if lam e = 2 then 1 else lam e := by rfl
@[simp, grind =] theorem toWeakLabeling_apply (lam : Sym2 ι → ZMod 3) (e : Sym2 ι) :
    toWeakLabeling lam e = if lam e = 2 then 1 else lam e := by rfl
private lemma three_le_link (hK : K.IsClosedSurfaceTriangulation) (v : ι) :
    3 ≤ (K.vertexLink v).vertices.ncard :=
  (isInteriorVertex_iff.mp (hK.isInteriorVertex v)).three_le_ncard_vertices
private lemma link_mem_range {v w : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsLinkCycleEnum K v hm c) (h : K.oneSkeleton.Adj v w) : w ∈ Set.range c :=
  hc.2.1 ▸ mem_vertices_vertexLink_iff.mpr h
private lemma eq_of_zmod_eq {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  rw [← Nat.mod_eq_of_lt ha, ← Nat.mod_eq_of_lt hb]; exact (ZMod.natCast_eq_natCast_iff' a b n).mp h
private lemma natCast_mod_eq (n a : ℕ) : ((a % n : ℕ) : ZMod n) = (a : ZMod n) :=
  (ZMod.natCast_eq_natCast_iff' _ _ n).mpr (Nat.mod_mod a n)
private lemma natCast_sub_one_sub {n a : ℕ} (ha : a < n) :
    ((n - 1 - a : ℕ) : ZMod n) = -1 - (a : ZMod n) := by
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
private lemma mod_inv_add {n a b : ℕ} (hn : 0 < n) (ha : a < n) :
    ((a + n - b % n) % n + b) % n = a :=
  eq_of_zmod_eq (Nat.mod_lt _ hn) ha <| by
    have hb := Nat.mod_lt b hn
    rw [natCast_mod_eq, Nat.cast_add, natCast_mod_eq, Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self, natCast_mod_eq]; ring
private lemma zmod3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl) | ⟨2, _⟩ => Or.inr (Or.inr rfl)
private lemma natCast_mod_eq_of_three_dvd {m : ℕ} (h3 : 3 ∣ m) (k : ℕ) :
    ((k % m : ℕ) : ZMod 3) = (k : ZMod 3) :=
  let ⟨q, hq⟩ := h3; (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr (hq ▸ Nat.mod_mul_right_mod k 3 q)
private lemma mod3_cycNext {m : ℕ} (hm0 : 0 < m) (h3 : 3 ∣ m) (i : Fin m) :
    (cycNext hm0 i).val % 3 = (i.val + 1) % 3 := by
  obtain ⟨q, rfl⟩ := h3; simp only [cycNext_val, Nat.mod_mul_right_mod]
private lemma mod3_cycPrev {m : ℕ} (hm0 : 0 < m) (h3 : 3 ∣ m) (i : Fin m) :
    (cycPrev hm0 i).val % 3 = (i.val + 2) % 3 := by
  obtain ⟨q, rfl⟩ := h3; simp only [cycPrev_val, Nat.mod_mul_right_mod]; omega
section TriHelpers
variable [DecidableEq ι]
private lemma tri_swap12 (a b c : ι) : ({b, a, c} : Finset ι) = {a, b, c} := by ext; simp; tauto
private lemma tri_swap23 (a b c : ι) : ({a, c, b} : Finset ι) = {a, b, c} := by ext; simp; tauto
private lemma tri_cyc (a b c : ι) : ({b, c, a} : Finset ι) = {a, b, c} := by ext; simp; tauto
private lemma tri_cyc2 (a b c : ι) : ({c, a, b} : Finset ι) = {a, b, c} := by ext; simp; tauto
private lemma card_triple {a b c : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
private lemma edge_adj_of_tri {a b c : ι} (hab : a ≠ b) (hmem : ({a, b, c} : Finset ι) ∈ K) :
    K.oneSkeleton.Adj a b :=
  AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab, (K.isRelLowerSet_faces hmem).2
    (fun _ hx ↦ by simp at hx ⊢; tauto) (Finset.insert_nonempty a {b})⟩
private lemma exists_unique_other_tri_vert (hK : K.IsClosedSurfaceTriangulation) {a b c : ι}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hmem : ({a, b, c} : Finset ι) ∈ K) :
    ∃! d : ι, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ({b, c, d} : Finset ι) ∈ K := by
  obtain ⟨w₁, w₂, hwne, hw₁b, hw₁c, hw₂b, hw₂c, hm₁, hm₂, huniq⟩ :=
    hK.exists_two_triangles_of_edge (edge_adj_of_tri hbc (by rwa [tri_cyc]))
  have hex {x y : ι} (hxb : x ≠ b) (hxc : x ≠ c) (h : ({b, c, x} : Finset ι) = {b, c, y}) :
      x = y := by
    have hm : x ∈ ({b, c, y} : Finset ι) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> first | rfl | exact absurd rfl hxb | exact absurd rfl hxc
  have hsub (d : ι) : ({b, c} : Finset ι) ⊆ {b, c, d} := fun _ hx ↦ by simp at hx ⊢; tauto
  have hmk u v (huv : u ≠ v) (hub : u ≠ b) (huc : u ≠ c) (hmu : ({b, c, u} : Finset ι) ∈ K)
      (hav : a = v) (hu : ∀ σ ∈ K, σ.card = 3 → {b, c} ⊆ σ → σ = {b, c, v} ∨ σ = {b, c, u}) :
      ∃! d, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ({b, c, d} : Finset ι) ∈ K :=
    ⟨u, ⟨hav ▸ huv, hub, huc, hmu⟩, fun d ⟨hda, hdb, hdc, hmd⟩ ↦
      (hu {b, c, d} hmd (card_triple hbc hdc.symm hdb.symm) (hsub d)).elim
        (fun h' ↦ absurd ((hex hdb hdc h').trans hav.symm) hda) (hex hdb hdc)⟩
  rcases huniq {b, c, a} (by rwa [tri_cyc]) (card_triple hbc hac.symm hab.symm) (hsub a) with h | h
  · exact hmk w₂ w₁ hwne.symm hw₂b hw₂c hm₂ (hex hab hac h) huniq
  · exact hmk w₁ w₂ hwne hw₁b hw₁c hm₁ (hex hab hac h) fun σ hs hc hsb ↦ (huniq σ hs hc hsb).symm
end TriHelpers
private lemma link_pair_eq_next_prev {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsLinkCycleEnum K v hm c) {a b₁ b₂ : ι} (hbne : b₁ ≠ b₂)
    (h1 : (K.vertexLink v).oneSkeleton.Adj a b₁) (h2 : (K.vertexLink v).oneSkeleton.Adj a b₂) :
    ∃ ia : Fin m, c ia = a ∧
      ((c (cycNext (by omega) ia) = b₁ ∧ c (cycPrev (by omega) ia) = b₂) ∨
       (c (cycPrev (by omega) ia) = b₁ ∧ c (cycNext (by omega) ia) = b₂)) := by
  have hm0 : 0 < m := by omega
  obtain ⟨ia, hia⟩ : a ∈ Set.range c := hc.2.1 ▸ mem_vertices_of_oneSkeleton_adj h1.symm
  obtain ⟨i₁, hi₁⟩ : b₁ ∈ Set.range c := hc.2.1 ▸ mem_vertices_of_oneSkeleton_adj h1
  obtain ⟨i₂, hi₂⟩ : b₂ ∈ Set.range c := hc.2.1 ▸ mem_vertices_of_oneSkeleton_adj h2
  have hne : i₁ ≠ i₂ := fun h ↦ hbne (hi₁.symm.trans (h ▸ hi₂)); refine ⟨ia, hia, ?_⟩
  rcases (cycAdj_iff_eq_next_or_prev hm0 ia i₁).mp ((hc.2.2 ia i₁).mp (hia ▸ hi₁ ▸ h1)) with
    rfl | rfl <;>
    rcases (cycAdj_iff_eq_next_or_prev hm0 ia i₂).mp ((hc.2.2 ia i₂).mp (hia ▸ hi₂ ▸ h2)) with
      h | h <;>
    first | exact absurd h.symm hne | (subst h; exact Or.inl ⟨hi₁, hi₂⟩)
          | (subst h; exact Or.inr ⟨hi₁, hi₂⟩)
private lemma isLinkCycleEnum_exists_shift_or_rev {v : ι} {m : ℕ} {hm : 3 ≤ m} {c₁ c₂ : Fin m → ι}
    (h₁ : IsLinkCycleEnum K v hm c₁) (h₂ : IsLinkCycleEnum K v hm c₂) :
    (∃ k : Fin m, ∀ i : Fin m, c₂ i = c₁ ⟨(i.val + k.val) % m, Nat.mod_lt _ (by omega)⟩) ∨
      (∃ k : Fin m, ∀ i : Fin m, c₂ i = c₁ ⟨m - 1 - (i.val + k.val) % m, by omega⟩) := by
  have hm0 : 0 < m := by omega
  have hfwd d₁ d₂ (hd₁ : IsLinkCycleEnum K v hm d₁) (hd₂ : IsLinkCycleEnum K v hm d₂) (s : Fin m)
      (hs0 : d₂ ⟨0, hm0⟩ = d₁ s) (hs1 : d₂ (cycNext hm0 ⟨0, hm0⟩) = d₁ (cycNext hm0 s)) :
      ∀ n (hn : n < m), d₂ ⟨n, hn⟩ = d₁ ⟨(n + s.val) % m, Nat.mod_lt _ hm0⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; rcases n with _ | _ | n
      · convert hs0 using 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt])
      · convert hs1 using 2 <;> apply Fin.ext <;> simp [cycNext_val, Nat.mod_eq_of_lt hn, add_comm]
      · let jc : Fin m := ⟨(n + 1 + s.val) % m, Nat.mod_lt _ hm0⟩
        have hadj : (K.vertexLink v).oneSkeleton.Adj (d₁ jc) (d₂ ⟨n + 2, hn⟩) :=
          ih (n + 1) (by omega) (by omega) ▸ (hd₂.2.2 ⟨n + 1, by omega⟩ ⟨n + 2, hn⟩).mpr
            ((cycAdj_iff_eq_next_or_prev hm0 _ _).mpr <| Or.inl <|
              Fin.ext (by simp [cycNext_val, Nat.mod_eq_of_lt hn]))
        obtain ⟨r, hr⟩ : d₂ ⟨n + 2, hn⟩ ∈ Set.range d₁ :=
          hd₁.2.1 ▸ mem_vertices_of_oneSkeleton_adj hadj
        rcases (cycAdj_iff_eq_next_or_prev hm0 jc r).mp ((hd₁.2.2 jc r).mp (hr ▸ hadj)) with
          rfl | rfl
        · exact hr ▸ congrArg d₁ (Fin.ext <| by
            simp only [cycNext_val, jc]; rw [Nat.mod_add_mod]; congr 1; omega)
        · let jp : Fin m := ⟨(n + s.val) % m, Nat.mod_lt _ hm0⟩
          have hjp : jp = cycPrev hm0 jc := by
            rw [← cycPrev_cycNext hm0 jp]; exact congrArg (cycPrev hm0) (Fin.ext <| by
              simp only [cycNext_val, jp, jc]; rw [Nat.mod_add_mod]; congr 1; omega)
          have hv := congrArg Fin.val
            (hd₂.1 (hr.symm.trans ((ih n (by omega) (by omega)).trans (congrArg d₁ hjp)).symm))
          dsimp only at hv; omega
  obtain ⟨k, hk⟩ : c₂ ⟨0, hm0⟩ ∈ Set.range c₁ := h₁.2.1 ▸ h₂.2.1 ▸ Set.mem_range_self _
  have hadj01 : (K.vertexLink v).oneSkeleton.Adj (c₁ k) (c₂ (cycNext hm0 ⟨0, hm0⟩)) :=
    hk ▸ (h₂.2.2 _ _).mpr ((cycAdj_iff_eq_next_or_prev hm0 _ _).mpr (Or.inl rfl))
  obtain ⟨j₁, hj₁⟩ : c₂ (cycNext hm0 ⟨0, hm0⟩) ∈ Set.range c₁ :=
    h₁.2.1 ▸ mem_vertices_of_oneSkeleton_adj hadj01
  rcases (cycAdj_iff_eq_next_or_prev hm0 k j₁).mp ((h₁.2.2 k j₁).mp (hj₁ ▸ hadj01)) with rfl | rfl
  · exact Or.inl ⟨k, fun i ↦ hfwd c₁ c₂ h₁ h₂ k hk.symm hj₁.symm i.val i.isLt⟩
  · right; let rev : Fin m → Fin m := fun i ↦ ⟨m - 1 - i.val, by omega⟩
    have hinv i : rev (rev i) = i := Fin.ext (by simp only [rev]; omega)
    have hinj : Function.Injective rev := fun i j h ↦ by rw [← hinv i, ← hinv j, h]
    have hnext i : rev (cycNext hm0 i) = cycPrev hm0 (rev i) := Fin.ext <|
      eq_of_zmod_eq (by omega) (cycPrev hm0 _).isLt <| by
        simp only [rev, cycNext_val, cycPrev_val, natCast_sub_one_sub (Nat.mod_lt _ hm0),
          natCast_mod_eq, Nat.cast_add]
        rw [Nat.cast_sub (by omega), Nat.cast_add, natCast_sub_one_sub i.isLt, ZMod.natCast_self]
        ring
    have hprev i : rev (cycPrev hm0 i) = cycNext hm0 (rev i) := by
      rw [← hinv (cycNext hm0 (rev i)), hnext, hinv]
    have hrev : IsLinkCycleEnum K v hm (fun i ↦ c₁ (rev i)) :=
      ⟨h₁.1.comp hinj, h₁.2.1.trans (Set.ext fun x ↦
          ⟨fun ⟨a, ha⟩ ↦ ⟨rev a, by change c₁ (rev (rev a)) = x; rw [hinv, ha]⟩,
           fun ⟨i, hi⟩ ↦ ⟨rev i, hi⟩⟩), fun i j ↦ by
        rw [h₁.2.2, cycAdj_iff_eq_next_or_prev hm0, cycAdj_iff_eq_next_or_prev hm0]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (hinj (by rwa [← hprev i] at h)))
            (fun h ↦ Or.inl (hinj (by rwa [← hnext i] at h))),
          fun h ↦ h.elim (fun h ↦ Or.inr (h ▸ hnext i)) (fun h ↦ Or.inl (h ▸ hprev i))⟩⟩
    exact ⟨rev k, fun i ↦ hfwd _ c₂ hrev h₂ (rev k)
      (by rw [hinv, hk]) (by rw [← hprev k, hinv, hj₁]) i.val i.isLt⟩
/-- Along an oriented link enumeration at `v`, a surface labeling advances by `+1` at each step. -/
theorem IsSurfaceLabeling.step_next (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} {lam : Sym2 ι → ZMod 3}
    (hlam : IsSurfaceLabeling K o lam) {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι}
    (hc : IsOrientedLinkEnum K o v hm c) (i : Fin m) :
    lam s(v, c (cycNext (by omega) i)) = lam s(v, c i) + 1 := by
  obtain ⟨a, ha⟩ := hlam v hm c hc
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ 3).mpr
    (mod3_cycNext (by omega) (hc.isLinkCycleEnum.three_dvd hK hdiv) i)
  rw [Nat.cast_add, Nat.cast_one] at h1; rw [ha _, ha i, h1, add_assoc]
/-- Any surface labeling is determined by its values on a single positively oriented link
enumeration at each vertex when `K` is $3$-divisible. -/
theorem isSurfaceLabeling_of_exists_enum (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {lam : Sym2 ι → ZMod 3}
    (h : ∀ v : ι, ∃ (m : ℕ) (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o v hm c ∧
      ∃ a : ZMod 3, ∀ i : Fin m, lam s(v, c i) = a + (i.val : ZMod 3)) :
    IsSurfaceLabeling K o lam := fun v _ hm c hc ↦ by
  obtain ⟨m₀, _, c₀, hc₀, a₀, ha₀⟩ := h v
  obtain rfl : _ = m₀ := hc.isLinkCycleEnum.card_eq.trans hc₀.isLinkCycleEnum.card_eq.symm
  obtain ⟨k, hk, _⟩ := hc₀.exists_unique_shift ho hc
  exact ⟨a₀ + (k.val : ZMod 3), fun i ↦ by
    rw [hk i, ha₀, natCast_mod_eq_of_three_dvd (hc.isLinkCycleEnum.three_dvd hK hdiv), Nat.cast_add]
    ring⟩
/-- A weak surface labeling condition holds along all cyclic link enumerations at `v` as soon as it
holds along one cyclic link enumeration at `v` (when `3 ∣ m`). -/
theorem isWeakSurfaceLabeling_of_exists_enum (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3}
    (hval : ∀ e : Sym2 ι, IsEdge K e → lam e = 0 ∨ lam e = 1)
    (h : ∀ v : ι, ∃ (m : ℕ) (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K v hm c ∧
      ∃ r : Fin 3, ∀ i : Fin m, lam s(v, c i) = 0 ↔ i.val % 3 = r.val) :
    IsWeakSurfaceLabeling K lam := ⟨hval, fun v m hm c hc ↦ by
  obtain ⟨m₀, _, c₀, hc₀, r₀, hr₀⟩ := h v
  obtain rfl : m = m₀ := hc.card_eq.trans hc₀.card_eq.symm
  obtain ⟨q, hq⟩ := hc.three_dvd hK hdiv; have hr := r₀.isLt
  have hmod3 (a : ℕ) : (a % m) % 3 = a % 3 := by rw [hq, Nat.mod_mul_right_mod]
  rcases isLinkCycleEnum_exists_shift_or_rev hc₀ hc with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨⟨(3 - k.val % 3 + r₀.val) % 3, Nat.mod_lt _ (by omega)⟩, fun i ↦ by
      rw [hk i, hr₀]; dsimp only; rw [hmod3]; omega⟩
  · exact ⟨⟨(3 - k.val % 3 + (2 - r₀.val)) % 3, Nat.mod_lt _ (by omega)⟩, fun i ↦ by
      rw [hk i, hr₀]; dsimp only
      have := Nat.mod_lt (i.val + k.val) (show 0 < m by omega)
      rw [show (m - 1 - (i.val + k.val) % m) % 3 = (5 - ((i.val + k.val) % m) % 3) % 3 by omega,
        hmod3]; omega⟩⟩
/-- Replacing every `2` by `1` turns a surface labeling into a weak surface labeling. -/
theorem IsSurfaceLabeling.toWeakLabeling (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {lam : Sym2 ι → ZMod 3} (hlam : IsSurfaceLabeling K o lam) :
    IsWeakSurfaceLabeling K (toWeakLabeling lam) :=
  isWeakSurfaceLabeling_of_exists_enum hK hdiv (fun e _ ↦ by
    simp only [toWeakLabeling_apply]
    rcases zmod3_cases (lam e) with h | h | h <;> rw [h] <;> decide) fun v ↦ by
    obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
    obtain ⟨a, ha⟩ := hlam v (three_le_link hK v) c hc
    refine ⟨_, three_le_link hK v, c, hc.isLinkCycleEnum, ⟨(-a).val, ZMod.val_lt _⟩, fun i ↦ ?_⟩
    have h1 : a + (i.val : ZMod 3) = 0 ↔ i.val % 3 = (-a).val := by
      rw [show a + (i.val : ZMod 3) = 0 ↔ (i.val : ZMod 3) = -a from
          ⟨eq_neg_of_add_eq_zero_right, fun h ↦ by rw [h, add_neg_cancel]⟩,
        ← ZMod.natCast_zmod_val (-a), ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (ZMod.val_lt (-a)), ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt (-a))]
    have h0 z : (if z = 2 then (1 : ZMod 3) else z) = 0 ↔ z = 0 := by
      rcases zmod3_cases z with rfl | rfl | rfl <;> decide
    rw [toWeakLabeling_apply, h0, ha i, h1]
/-- Every $2$-simplex `{u, v, w}` in a labeled surface carries all three labels `{0, 1, 2}` on
its sides (in particular, its three edge labels are pairwise distinct). -/
theorem IsSurfaceLabeling.triangle_labels [DecidableEq ι] (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {lam : Sym2 ι → ZMod 3} (hlam : IsSurfaceLabeling K o lam) {u v w : ι} (huv : u ≠ v)
    (hvw : v ≠ w) (huw : u ≠ w) (hmem : ({u, v, w} : Finset ι) ∈ K) :
    lam s(u, v) ≠ lam s(v, w) ∧ lam s(v, w) ≠ lam s(u, w) ∧ lam s(u, v) ≠ lam s(u, w) ∧
      ({lam s(u, v), lam s(v, w), lam s(u, w)} : Set (ZMod 3)) = Set.univ := by
  have hne1 (x : ZMod 3) : x ≠ x + 1 := by rcases zmod3_cases x with rfl | rfl | rfl <;> decide
  have hneq (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
      (habc : ({a, b, c} : Finset ι) ∈ K) : lam s(a, b) ≠ lam s(a, c) := by
    obtain ⟨d, hd⟩ := exists_isOrientedLinkEnum hK ho a; have hm := three_le_link hK a
    have hlk := oneSkeleton_vertexLink_adj_iff.mpr ⟨hbc, hab, hac, habc⟩
    obtain ⟨i, hi⟩ : b ∈ Set.range d :=
      hd.isLinkCycleEnum.2.1 ▸ mem_vertices_of_oneSkeleton_adj hlk.symm
    obtain ⟨j, hj⟩ : c ∈ Set.range d := hd.isLinkCycleEnum.2.1 ▸ mem_vertices_of_oneSkeleton_adj hlk
    rw [← hi, ← hj] at hlk ⊢
    rcases (cycAdj_iff_eq_next_or_prev (by omega) i j).mp
      ((hd.isLinkCycleEnum.2.2 i j).mp hlk) with rfl | rfl
    · rw [hlam.step_next hK hdiv hd i]; exact hne1 _
    · have hp := hlam.step_next hK hdiv hd (cycPrev (by omega) i)
      rw [cycNext_cycPrev] at hp; rw [hp]; exact (hne1 _).symm
  have h1 := Sym2.eq_swap (a := v) (b := u) ▸ hneq v u w huv.symm huw hvw (by rwa [tri_swap12])
  have h2 := Sym2.eq_swap (a := w) (b := v) ▸ Sym2.eq_swap (a := w) (b := u) ▸
    hneq w v u hvw.symm huv.symm huw.symm (by rw [tri_swap12, tri_cyc]; exact hmem)
  have h3 := hneq u v w huv hvw huw hmem
  refine ⟨h1, h2, h3, Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  rcases zmod3_cases (lam s(u, v)) with ha | ha | ha <;>
    rcases zmod3_cases (lam s(v, w)) with hb | hb | hb <;>
    rcases zmod3_cases (lam s(u, w)) with hc | hc | hc <;>
    simp only [ha, hb, hc, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3 ⊢ <;>
    first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
          | (rcases zmod3_cases y with rfl | rfl | rfl <;> decide)
/-- Knowing a surface labeling on a single edge determines it on all edges of a connected
oriented closed surface triangulation. -/
theorem IsSurfaceLabeling.eqOn_of_edge_eq (hK : K.IsClosedSurfaceTriangulation)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {lam₁ lam₂ : Sym2 ι → ZMod 3}
    (h₁ : IsSurfaceLabeling K o lam₁) (h₂ : IsSurfaceLabeling K o lam₂)
    {u₀ v₀ : ι} (huv₀ : K.oneSkeleton.Adj u₀ v₀) (heq : lam₁ s(u₀, v₀) = lam₂ s(u₀, v₀)) :
    ∀ e : Sym2 ι, IsEdge K e → lam₁ e = lam₂ e := by
  have hat_v (v w : ι) (hvw : K.oneSkeleton.Adj v w) (hvw_eq : lam₁ s(v, w) = lam₂ s(v, w))
      (x : ι) (hvx : K.oneSkeleton.Adj v x) : lam₁ s(v, x) = lam₂ s(v, x) := by
    obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho v
    obtain ⟨a₁, ha₁⟩ := h₁ v (three_le_link hK v) c hc
    obtain ⟨a₂, ha₂⟩ := h₂ v (three_le_link hK v) c hc
    obtain ⟨i, hi⟩ := link_mem_range hc.isLinkCycleEnum hvw
    obtain ⟨j, hj⟩ := link_mem_range hc.isLinkCycleEnum hvx
    have ha : a₁ = a₂ := add_right_cancel (by rwa [← hi, ha₁ i, ha₂ i] at hvw_eq)
    rw [← hj, ha₁ j, ha₂ j, ha]
  have hwalk : ∀ {a b : ι} (_ : K.oneSkeleton.Walk a b),
      (∀ x, K.oneSkeleton.Adj a x → lam₁ s(a, x) = lam₂ s(a, x)) →
      ∀ x, K.oneSkeleton.Adj b x → lam₁ s(b, x) = lam₂ s(b, x) := fun p ↦ by
    induction p with
    | nil => exact id
    | cons hab _ ih => exact fun ha ↦ ih (hat_v _ _ hab.symm (Sym2.eq_swap ▸ ha _ hab))
  intro e he; obtain ⟨u, v, rfl, huv⟩ := isEdge_iff.mp he
  obtain ⟨p⟩ := hK.isSurfaceTriangulation.oneSkeleton_connected u₀ u
  exact hwalk p (hat_v u₀ v₀ huv₀ heq) v huv
private lemma weak_three_consec (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3} (hlam : IsWeakSurfaceLabeling K lam)
    {v : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} (hc : IsLinkCycleEnum K v hm c) (i : Fin m) :
    (lam s(v, c (cycPrev (by omega) i)) = 0 ∧ lam s(v, c i) = 1 ∧
      lam s(v, c (cycNext (by omega) i)) = 1) ∨
    (lam s(v, c (cycPrev (by omega) i)) = 1 ∧ lam s(v, c i) = 0 ∧
      lam s(v, c (cycNext (by omega) i)) = 1) ∨
    (lam s(v, c (cycPrev (by omega) i)) = 1 ∧ lam s(v, c i) = 1 ∧
      lam s(v, c (cycNext (by omega) i)) = 0) := by
  have hm0 : 0 < m := by omega
  have h3 := hc.three_dvd hK hdiv; obtain ⟨r, hr⟩ := hlam.2 v hm c hc; have := r.isLt
  have hv1 j (hj : lam s(v, c j) ≠ 0) : lam s(v, c j) = 1 :=
    (hlam.1 _ (isEdge_sym2_iff.mpr (hc.adj_vert j))).resolve_left hj
  have hp := hr (cycPrev hm0 i); rw [mod3_cycPrev hm0 h3 i] at hp
  have hi := hr i; have hn := hr (cycNext hm0 i); rw [mod3_cycNext hm0 h3 i] at hn
  by_cases h1 : (i.val + 2) % 3 = r.val
  · exact Or.inl ⟨hp.mpr h1, hv1 _ (fun h ↦ by have := hi.mp h; omega),
      hv1 _ (fun h ↦ by have := hn.mp h; omega)⟩
  · by_cases h2 : i.val % 3 = r.val
    · exact Or.inr (Or.inl ⟨hv1 _ (fun h ↦ by have := hp.mp h; omega), hi.mpr h2,
        hv1 _ (fun h ↦ by have := hn.mp h; omega)⟩)
    · exact Or.inr (Or.inr ⟨hv1 _ (fun h ↦ by have := hp.mp h; omega),
        hv1 _ (fun h ↦ by have := hi.mp h; omega), hn.mpr (by omega)⟩)
private lemma weak_two_tris_at_vert [DecidableEq ι] (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3} (hlam : IsWeakSurfaceLabeling K lam)
    {a b c d : ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d)
    (hcd : c ≠ d) (hm1 : ({a, b, c} : Finset ι) ∈ K) (hm2 : ({a, b, d} : Finset ι) ∈ K) :
    (lam s(a, c) = 0 ∧ lam s(a, b) = 1 ∧ lam s(a, d) = 1) ∨
    (lam s(a, c) = 1 ∧ lam s(a, b) = 0 ∧ lam s(a, d) = 1) ∨
    (lam s(a, c) = 1 ∧ lam s(a, b) = 1 ∧ lam s(a, d) = 0) := by
  obtain ⟨e, he⟩ := exists_isLinkCycleEnum hK a
  obtain ⟨ib, hib, hpn⟩ := link_pair_eq_next_prev he hcd
    (oneSkeleton_vertexLink_adj_iff.mpr ⟨hbc, hab, hac, hm1⟩)
    (oneSkeleton_vertexLink_adj_iff.mpr ⟨hbd, hab, had, hm2⟩)
  have hcon := weak_three_consec hK hdiv hlam he ib
  rcases hpn with ⟨hc', hd'⟩ | ⟨hc', hd'⟩ <;> rw [hib, hc', hd'] at hcon
  · rcases hcon with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨h3, h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h3, h2, h1⟩)
    · exact Or.inl ⟨h3, h2, h1⟩
  · exact hcon
private lemma weak_not_both_zero [DecidableEq ι] (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3} (hlam : IsWeakSurfaceLabeling K lam)
    {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hmem : ({u, v, w} : Finset ι) ∈ K) (h1 : lam s(u, v) = 0) (h2 : lam s(u, w) = 0) : False := by
  obtain ⟨c, hc⟩ := exists_isLinkCycleEnum hK u
  have hm := three_le_link hK u; have hm0 : 0 < (K.vertexLink u).vertices.ncard := by omega
  have hlk := oneSkeleton_vertexLink_adj_iff.mpr ⟨hvw, huv, huw, hmem⟩
  obtain ⟨i, hi⟩ : v ∈ Set.range c := hc.2.1 ▸ mem_vertices_of_oneSkeleton_adj hlk.symm
  obtain ⟨j, hj⟩ : w ∈ Set.range c := hc.2.1 ▸ mem_vertices_of_oneSkeleton_adj hlk
  obtain ⟨r, hr⟩ := hlam.2 u hm c hc
  have hri := (hr i).mp (hi ▸ h1); have hrj := (hr j).mp (hj ▸ h2)
  rcases (cycAdj_iff_eq_next_or_prev hm0 i j).mp ((hc.2.2 i j).mp (hi ▸ hj ▸ hlk)) with rfl | rfl
  · rw [mod3_cycNext hm0 (hc.three_dvd hK hdiv) i] at hrj; omega
  · rw [mod3_cycPrev hm0 (hc.three_dvd hK hdiv) i] at hrj; omega
/-- Every $2$-simplex `{u, v, w}` in a weakly labeled $3$-divisible closed surface triangulation
carries exactly one `0`-edge and two `1`-edges on its sides. -/
theorem IsWeakSurfaceLabeling.triangle_labels [DecidableEq ι] (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3} (hlam : IsWeakSurfaceLabeling K lam)
    {u v w : ι} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hmem : ({u, v, w} : Finset ι) ∈ K) :
    (lam s(u, v) = 0 ∧ lam s(v, w) = 1 ∧ lam s(u, w) = 1) ∨
    (lam s(u, v) = 1 ∧ lam s(v, w) = 0 ∧ lam s(u, w) = 1) ∨
    (lam s(u, v) = 1 ∧ lam s(v, w) = 1 ∧ lam s(u, w) = 0) := by
  have hvuw : ({v, u, w} : Finset ι) ∈ K := by rwa [tri_swap12]
  have hv_uv := hlam.1 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri huv hmem))
  have hv_vw := hlam.1 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri hvw (by rwa [tri_cyc])))
  have hv_uw := hlam.1 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri huw (by rwa [tri_swap23])))
  rcases hv_uv with h0uv | h1uv
  · exact Or.inl ⟨h0uv, hv_vw.resolve_left (weak_not_both_zero hK hdiv hlam huv.symm huw hvw hvuw
        (Sym2.eq_swap ▸ h0uv)),
      hv_uw.resolve_left (weak_not_both_zero hK hdiv hlam huv hvw huw hmem h0uv)⟩
  · rcases hv_vw with h0vw | h1vw
    · exact Or.inr (Or.inl ⟨h1uv, h0vw, hv_uw.resolve_left fun h ↦ weak_not_both_zero hK hdiv hlam
        huw.symm huv hvw.symm (by rwa [tri_cyc2]) (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h0vw)⟩)
    · rcases hv_uw with h0uw | h1uw
      · exact Or.inr (Or.inr ⟨h1uv, h1vw, h0uw⟩)
      · exfalso; have hne10 : (1 : ZMod 3) ≠ 0 := by decide
        have h30 {a b c d} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d)
            (hcd : c ≠ d) (hm1 : ({a, b, c} : Finset ι) ∈ K) (hm2 : ({a, b, d} : Finset ι) ∈ K)
            (h1ab : lam s(a, b) = 1) (h1ac : lam s(a, c) = 1) : lam s(a, d) = 0 := by
          rcases weak_two_tris_at_vert hK hdiv hlam hab hbc hac hbd had hcd hm1 hm2 with
            ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;>
            first | exact h | exact absurd (h1ac.symm.trans h) hne10
                  | exact absurd (h1ab.symm.trans h) hne10
        obtain ⟨x, ⟨hxw, hxu, hxv, hmx⟩, _⟩ :=
          exists_unique_other_tri_vert hK huw.symm huv hvw.symm (by rwa [tri_cyc2])
        exact weak_not_both_zero hK hdiv hlam hxu huv hxv (by rwa [tri_cyc2])
          (Sym2.eq_swap ▸ h30 huv hvw huw hxv.symm hxu.symm hxw.symm hmem hmx h1uv h1uw)
          (Sym2.eq_swap ▸ h30 huv.symm huw hvw hxu.symm hxv.symm hxw.symm hvuw
            (by rwa [tri_swap12]) (Sym2.eq_swap ▸ h1uv) h1vw)
end LabelDefs

/-! ### 2. Promoting Weak Labelings to Labelings and Bijection (Theorem 3) -/
section PromotionAndBijection
variable {ι : Type*} {K : AbstractSimplicialComplex ι}
private noncomputable def localPromote (K : AbstractSimplicialComplex ι)
    (hK : K.IsClosedSurfaceTriangulation) (o : ι → ι → ι → Bool) (ho : IsCombOrientation K o)
    (lam' : Sym2 ι → ZMod 3) (v w : ι) : ZMod 3 := by
  classical
  exact if h : K.oneSkeleton.Adj v w then
    let c := (exists_isOrientedLinkEnum hK ho v).choose; have hm := three_le_link hK v
    have hw := link_mem_range (exists_isOrientedLinkEnum hK ho v).choose_spec.isLinkCycleEnum h
    if lam' s(v, w) = 0 then 0
    else if lam' s(v, c (cycPrev (by omega) hw.choose)) = 0 then 1 else 2
  else 0
private lemma localPromote_eq_of_enum (hK : K.IsClosedSurfaceTriangulation)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (lam' : Sym2 ι → ZMod 3) {v : ι} {m : ℕ}
    {hm : 3 ≤ m} {c : Fin m → ι} (hc : IsOrientedLinkEnum K o v hm c) (i : Fin m) :
    localPromote K hK o ho lam' v (c i) = if lam' s(v, c i) = 0 then 0
      else if lam' s(v, c (cycPrev (by omega) i)) = 0 then 1 else 2 := by
  classical
  simp only [localPromote, dite_eq_left (hc.isLinkCycleEnum.adj_vert i)]
  let c₀ := (exists_isOrientedLinkEnum hK ho v).choose
  have hc₀ := (exists_isOrientedLinkEnum hK ho v).choose_spec
  obtain rfl : (K.vertexLink v).vertices.ncard = m := hc.isLinkCycleEnum.card_eq.symm
  obtain ⟨k, hk, _⟩ := hc₀.exists_unique_shift ho hc
  have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
  have hprev (hw : c i ∈ Set.range c₀) : c₀ (cycPrev hm0 hw.choose) = c (cycPrev hm0 i) := by
    have hch : hw.choose = ⟨(i.val + k.val) % _, Nat.mod_lt _ hm0⟩ :=
      (isOrientedLinkEnum_iff.mp hc₀).1 (hw.choose_spec.trans (hk i))
    rw [hch, hk (cycPrev hm0 i)]
    exact congrArg c₀ (Fin.ext <| eq_of_zmod_eq (cycPrev hm0 _).isLt (Nat.mod_lt _ hm0) <| by
      simp only [cycPrev_val, natCast_mod_eq, Nat.cast_add]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add,
        natCast_mod_eq, Nat.cast_add, ZMod.natCast_self]; ring)
  change (if lam' s(v, c i) = 0 then 0 else if lam' s(v, c₀ (cycPrev hm0 _)) = 0 then 1 else 2) = _
  rw [hprev]
private lemma orientedLink_next_prev_of_ori {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {v a b : ι} {m : ℕ} {hm : 3 ≤ m} {c : Fin m → ι} (hc : IsOrientedLinkEnum K o v hm c)
    {ia : Fin m} (hia : c ia = a) (hadj : (K.vertexLink v).oneSkeleton.Adj a b) :
    (o v a b = true → c (cycNext (by omega) ia) = b) ∧
    (o v b a = true → c (cycPrev (by omega) ia) = b) := by
  classical
  obtain ⟨_, hv, ha, hori⟩ := isOrientedLinkEnum_iff.mp hc; have hm0 : 0 < m := by omega
  obtain ⟨j, hj⟩ : b ∈ Set.range c := hv ▸ mem_vertices_of_oneSkeleton_adj hadj
  rw [← hia, ← hj] at hadj; obtain ⟨hba, hva, hvb, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp hadj
  rcases (cycAdj_iff_eq_next_or_prev hm0 ia j).mp ((ha ia j).mp hadj) with rfl | rfl
  · refine ⟨fun _ ↦ hj, fun ht ↦ False.elim ?_⟩
    have hf := ((isCombOrientation_iff.mp ho).1 v _ _ hva hba hvb
      ⟨{v, c ia, c (cycNext hm0 ia)}, hmem, by simp⟩).2
    rw [hori ia, hia, hj, ht] at hf; cases hf
  · refine ⟨fun ht ↦ False.elim ?_, fun _ ↦ hj⟩
    have hp := hori (cycPrev hm0 ia); rw [cycNext_cycPrev] at hp
    have hf := ((isCombOrientation_iff.mp ho).1 v _ _ hvb hba.symm hva
      ⟨{v, c (cycPrev hm0 ia), c ia}, by rwa [tri_swap23], by simp⟩).2
    rw [hp, hia, hj, ht] at hf; cases hf
private lemma localPromote_symm (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {lam' : Sym2 ι → ZMod 3} (hlam' : IsWeakSurfaceLabeling K lam') (u v : ι) :
    localPromote K hK o ho lam' u v = localPromote K hK o ho lam' v u := by
  classical
  have h1 a b (hab : K.oneSkeleton.Adj a b) (h1ab : localPromote K hK o ho lam' a b = 1) :
      localPromote K hK o ho lam' b a = 1 := by
    obtain ⟨ca, hca⟩ := exists_isOrientedLinkEnum hK ho a
    obtain ⟨cb, hcb⟩ := exists_isOrientedLinkEnum hK ho b
    have hma := three_le_link hK a; have hma0 : 0 < (K.vertexLink a).vertices.ncard := by omega
    obtain ⟨ia, hia⟩ := link_mem_range hca.isLinkCycleEnum hab
    obtain ⟨ib, hib⟩ := link_mem_range hcb.isLinkCycleEnum hab.symm
    rw [← hia, localPromote_eq_of_enum hK ho lam' hca ia] at h1ab
    rw [← hib, localPromote_eq_of_enum hK ho lam' hcb ib]
    have hne10 : (1 : ZMod 3) ≠ 0 := by decide
    have h0 : lam' s(a, b) ≠ 0 := fun h ↦ by
      simp only [h, hia, ↓reduceIte] at h1ab; exact absurd h1ab.symm hne10
    have h0p : lam' s(a, ca (cycPrev hma0 ia)) = 0 := by
      by_contra hp; simp only [h0, hp, hia, ↓reduceIte] at h1ab; exact absurd h1ab (by decide)
    have h0ba : lam' s(b, cb ib) ≠ 0 := by rwa [hib, Sym2.eq_swap]
    simp only [h0ba, ↓reduceIte]; set w := ca (cycNext hma0 ia)
    obtain ⟨hbw, hab_ne, haw, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp <| hia ▸
      ((isOrientedLinkEnum_iff.mp hca).2.2.1 ia _).mpr
        ((cycAdj_iff_eq_next_or_prev hma0 ia _).mpr (Or.inl rfl))
    have h0bw : lam' s(b, w) = 0 := by
      obtain ⟨_, h1ab', h1aw⟩ | ⟨_, h0', _⟩ | ⟨h1p, _, _⟩ :=
        weak_three_consec hK hdiv hlam' hca.isLinkCycleEnum ia
      · rcases hlam'.triangle_labels hK hdiv hab_ne hbw haw hmem with
          ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;>
          [exact absurd ((hia ▸ h1ab').symm.trans h) hne10; exact h;
            exact absurd (h1aw.symm.trans h) hne10]
      · exact absurd (hia ▸ h0') h0
      · exact absurd h0p (by rw [h1p]; decide)
    have ho_bwa : o b w a = true :=
      (ho.cyclic_shift hab_ne hbw haw ⟨{a, b, ca (cycNext hma0 ia)}, hmem, by simp⟩).trans
        (by simpa only [hia] using (isOrientedLinkEnum_iff.mp hca).2.2.2 ia)
    rw [(orientedLink_next_prev_of_ori ho hcb hib (oneSkeleton_vertexLink_adj_iff.mpr
      ⟨haw, hab_ne.symm, hbw, by rwa [tri_swap12]⟩)).2 ho_bwa]
    exact ite_eq_left_iff.mpr fun h ↦ absurd h0bw h
  have h0 a b (hab : K.oneSkeleton.Adj a b) :
      localPromote K hK o ho lam' a b = 0 ↔ lam' s(a, b) = 0 := by
    obtain ⟨ca, hca⟩ := exists_isOrientedLinkEnum hK ho a
    obtain ⟨ia, hia⟩ := link_mem_range hca.isLinkCycleEnum hab
    rw [← hia, localPromote_eq_of_enum hK ho lam' hca ia]
    by_cases h1 : lam' s(a, b) = 0 <;> simp only [hia, h1, ↓reduceIte, iff_false]
    split_ifs <;> decide
  by_cases huv : K.oneSkeleton.Adj u v
  · rcases zmod3_cases (localPromote K hK o ho lam' u v) with hu | hu | hu
    · exact hu.trans (((h0 v u huv.symm).mpr (Sym2.eq_swap ▸ (h0 u v huv).mp hu))).symm
    · exact hu.trans (h1 u v huv hu).symm
    · rcases zmod3_cases (localPromote K hK o ho lam' v u) with hv | hv | hv
      · exact absurd ((h0 u v huv).mpr (Sym2.eq_swap ▸ (h0 v u huv.symm).mp hv)) (hu ▸ by decide)
      · exact absurd (h1 v u huv.symm hv) (hu ▸ by decide)
      · exact hu.trans hv.symm
  · have hvu : ¬ K.oneSkeleton.Adj v u := fun h ↦ huv h.symm
    simp only [localPromote, huv, hvu, ↓reduceDIte]
/-- Canonical promotion of a weak surface labeling `lam'` to a surface labeling on an oriented
$3$-divisible closed surface triangulation `(K, o)` (Theorem 3), vanishing off `IsEdge K`. -/
noncomputable def promoteWeakLabeling (K : AbstractSimplicialComplex ι)
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    (o : ι → ι → ι → Bool) (ho : IsCombOrientation K o) (lam' : Sym2 ι → ZMod 3)
    (hlam' : IsWeakSurfaceLabeling K lam') : Sym2 ι → ZMod 3 :=
  Sym2.lift ⟨localPromote K hK o ho lam', localPromote_symm hK hdiv ho hlam'⟩
/-- **Theorem 3** (`main.tex`, lines 162--164):
Every weak surface labeling `lam'` on a $3$-divisible oriented closed surface triangulation `(K, o)`
lifts to a surface labeling `lam` whose collapse `2 ↦ 1` recovers `lam'` on all edges of `K`. -/
theorem IsWeakSurfaceLabeling.exists_isSurfaceLabeling (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    {lam' : Sym2 ι → ZMod 3} (hlam' : IsWeakSurfaceLabeling K lam') :
    ∃ lam : Sym2 ι → ZMod 3, IsSurfaceLabeling K o lam ∧
      (∀ e, IsEdge K e → toWeakLabeling lam e = lam' e) ∧ (∀ e, ¬ IsEdge K e → lam e = 0) :=
  ⟨promoteWeakLabeling K hK hdiv o ho lam' hlam', fun v m hm c hc ↦ by
    obtain ⟨r, hr⟩ := hlam'.2 v hm c hc.isLinkCycleEnum; have hm0 : 0 < m := by omega
    refine ⟨-(r.val : ZMod 3), fun i ↦ ?_⟩
    change localPromote K hK o ho lam' v (c i) = -(r.val : ZMod 3) + (i.val : ZMod 3)
    rw [localPromote_eq_of_enum hK ho lam' hc i]
    simp only [hr i, hr (cycPrev hm0 i), mod3_cycPrev hm0 (hc.isLinkCycleEnum.three_dvd hK hdiv) i]
    rw [← natCast_mod_eq 3 i.val, show (i.val + 2) % 3 = (i.val % 3 + 2) % 3 by omega]
    have hri := r.isLt
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr' | hr' | hr' <;>
      rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with hi' | hi' | hi' <;>
      simp only [hr', hi'] <;> decide, fun e he ↦ by
    obtain ⟨u, v, rfl, huv⟩ := isEdge_iff.mp he
    obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho u
    have hm := three_le_link hK u; obtain ⟨i, hi⟩ := link_mem_range hc.isLinkCycleEnum huv
    rw [← hi, toWeakLabeling_apply]
    change (if localPromote K hK o ho lam' u (c i) = 2 then 1
      else localPromote K hK o ho lam' u (c i)) = lam' s(u, c i)
    rw [localPromote_eq_of_enum hK ho lam' hc i]
    rcases hlam'.1 _ (isEdge_sym2_iff.mpr (hc.isLinkCycleEnum.adj_vert i)) with h0 | h1
    · simp only [h0, ↓reduceIte]; decide
    · by_cases hp : lam' s(u, c (cycPrev (by omega) i)) = 0 <;>
        simp only [hp, ↓reduceIte, h1] <;> decide, fun e he ↦
    Sym2.ind (fun u v hne ↦ by
      have hadj : ¬ K.oneSkeleton.Adj u v := fun h ↦ hne (isEdge_sym2_iff.mpr h)
      change localPromote K hK o ho lam' u v = 0; simp only [localPromote, hadj, ↓reduceDIte]) e he⟩
/-- **Bijection remark after Theorem 3** (`main.tex`, line 177):
On a $3$-divisible oriented closed surface triangulation `(K, o)`, sending `2 ↦ 1` defines a
bijection between surface labelings and weak surface labelings (normalized off `IsEdge K`). -/
noncomputable def surfaceLabelingEquivWeakSurfaceLabeling (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) :
    {lam : Sym2 ι → ZMod 3 // IsSurfaceLabeling K o lam ∧ ∀ e, ¬ IsEdge K e → lam e = 0} ≃
      {lam' : Sym2 ι → ZMod 3 //
        IsWeakSurfaceLabeling K lam' ∧ ∀ e, ¬ IsEdge K e → lam' e = 0} where
  toFun x := ⟨toWeakLabeling x.1, x.2.1.toWeakLabeling hK hdiv ho, fun e he ↦ by
    rw [toWeakLabeling_apply, x.2.2 e he]; decide⟩
  invFun y := let h := y.2.1.exists_isSurfaceLabeling hK hdiv ho
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  left_inv x := Subtype.ext <| funext fun e ↦ by
    let h := (x.2.1.toWeakLabeling hK hdiv ho).exists_isSurfaceLabeling hK hdiv ho
    change h.choose e = x.1 e
    by_cases he : IsEdge K e
    · obtain ⟨u, v, rfl, huv⟩ := isEdge_iff.mp he
      obtain ⟨c, hc⟩ := exists_isOrientedLinkEnum hK ho u
      have hm := three_le_link hK u; obtain ⟨i, hi⟩ := link_mem_range hc.isLinkCycleEnum huv
      obtain ⟨a₁, ha₁⟩ := h.choose_spec.1 u hm c hc; obtain ⟨a₂, ha₂⟩ := x.2.1 u hm c hc
      let j₀ : Fin (K.vertexLink u).vertices.ncard :=
        ⟨(-a₂).val, by have := ZMod.val_lt (-a₂); omega⟩
      have h0eq z : (if z = 2 then (1 : ZMod 3) else z) = 0 ↔ z = 0 := by
        rcases zmod3_cases z with rfl | rfl | rfl <;> decide
      have hh0 : a₁ + (j₀.val : ZMod 3) = 0 := by
        rw [← ha₁ j₀, ← h0eq, ← toWeakLabeling_apply,
          h.choose_spec.2.1 _ (isEdge_sym2_iff.mpr (hc.isLinkCycleEnum.adj_vert j₀)),
          toWeakLabeling_apply, h0eq, ha₂ j₀]; simp [j₀]
      have haeq : a₁ = a₂ := (eq_neg_of_add_eq_zero_left hh0).trans (by simp [j₀])
      rw [← hi, ha₁ i, ha₂ i, haeq]
    · exact (h.choose_spec.2.2 e he).trans (x.2.2 e he).symm
  right_inv y := Subtype.ext <| funext fun e ↦ by
    let h := y.2.1.exists_isSurfaceLabeling hK hdiv ho; change toWeakLabeling h.choose e = y.1 e
    by_cases he : IsEdge K e
    · exact h.choose_spec.2.1 e he
    · rw [toWeakLabeling_apply, h.choose_spec.2.2 e he, y.2.2 e he]; decide
@[simp] theorem surfaceLabelingEquivWeakSurfaceLabeling_apply (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    (x : {lam : Sym2 ι → ZMod 3 // IsSurfaceLabeling K o lam ∧ ∀ e, ¬ IsEdge K e → lam e = 0}) :
    (surfaceLabelingEquivWeakSurfaceLabeling hK hdiv ho x).1 = toWeakLabeling x.1 := by rfl
end PromotionAndBijection

/-! ### 3. Counting Labelings (Lemma 1) and Non-Orientable Uniqueness -/
section CountingAndUniqueness
variable {ι : Type*} {K : AbstractSimplicialComplex ι}
private lemma exists_edge_of_closedSurface (hK : K.IsClosedSurfaceTriangulation) :
    ∃ u v : ι, K.oneSkeleton.Adj u v := by
  obtain ⟨u⟩ := hK.isSurfaceTriangulation.nonempty
  obtain ⟨c, hc⟩ := exists_isLinkCycleEnum hK u; have hm := three_le_link hK u
  exact ⟨u, c ⟨0, by omega⟩, hc.adj_vert ⟨0, by omega⟩⟩
/-- Shifting a surface labeling by a constant `c₀ : ZMod 3` yields a surface labeling. -/
theorem IsSurfaceLabeling.add_const {o : ι → ι → ι → Bool} {lam : Sym2 ι → ZMod 3}
    (hlam : IsSurfaceLabeling K o lam) (c₀ : ZMod 3) :
    IsSurfaceLabeling K o (fun e ↦ lam e + c₀) := fun v _ hm c hc ↦
  let ⟨a, ha⟩ := hlam v hm c hc; ⟨a + c₀, fun i ↦ by dsimp only; rw [ha i]; ring⟩
/-- Any two surface labelings on a connected oriented closed surface triangulation differ on
`IsEdge K` by a global additive constant in `ZMod 3`. -/
theorem IsSurfaceLabeling.eqOn_add_const (hK : K.IsClosedSurfaceTriangulation)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) {lam₀ lam : Sym2 ι → ZMod 3}
    (h₀ : IsSurfaceLabeling K o lam₀) (h : IsSurfaceLabeling K o lam) :
    ∃ c₀ : ZMod 3, ∀ e : Sym2 ι, IsEdge K e → lam e = lam₀ e + c₀ :=
  let ⟨u₀, v₀, huv₀⟩ := exists_edge_of_closedSurface hK
  ⟨lam s(u₀, v₀) - lam₀ s(u₀, v₀), h.eqOn_of_edge_eq hK ho (h₀.add_const _) huv₀ (by ring)⟩
/-- **Lemma 1** (`main.tex`, lines 179--181):
If a connected $3$-divisible oriented closed surface triangulation admits a surface labeling, then
it has exactly three distinct surface labelings on `IsEdge K` (normalized to `0` off `IsEdge K`),
namely `lam₀`, `lam₀ + 1`, and `lam₀ + 2`. -/
theorem ncard_isSurfaceLabeling_eq_three (hK : K.IsClosedSurfaceTriangulation)
    {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o) (hex : ∃ lam, IsSurfaceLabeling K o lam) :
    ({lam : Sym2 ι → ZMod 3 | IsSurfaceLabeling K o lam ∧ ∀ e, ¬ IsEdge K e → lam e = 0}).ncard =
      3 := by
  classical
  obtain ⟨lam₀, hlam₀⟩ := hex
  let shift : ZMod 3 → (Sym2 ι → ZMod 3) := fun c e ↦ if IsEdge K e then lam₀ e + c else 0
  have hinj : Function.Injective shift := fun c₁ c₂ heq ↦ by
    obtain ⟨u₀, v₀, huv₀⟩ := exists_edge_of_closedSurface hK; have hval := congrFun heq s(u₀, v₀)
    simp only [shift, isEdge_sym2_iff.mpr huv₀, ↓reduceIte] at hval; exact add_left_cancel hval
  have hrange : {lam : Sym2 ι → ZMod 3 |
      IsSurfaceLabeling K o lam ∧ ∀ e, ¬ IsEdge K e → lam e = 0} = Set.range shift := by
    ext lam; simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨fun ⟨hlam, hoff⟩ ↦ let ⟨c₀, hc₀⟩ := hlam₀.eqOn_add_const hK ho hlam
      ⟨c₀, funext fun e ↦ by
        by_cases he : IsEdge K e <;> simp only [shift, he, ↓reduceIte]
        · exact (hc₀ e he).symm
        · exact (hoff e he).symm⟩,
      fun ⟨c₀, hc₀⟩ ↦ hc₀ ▸ ⟨fun v _ hm c hc ↦ let ⟨a, ha⟩ := hlam₀ v hm c hc
        ⟨a + c₀, fun i ↦ by
          simp only [shift, isEdge_sym2_iff.mpr (hc.isLinkCycleEnum.adj_vert i), ↓reduceIte, ha i]
          ring⟩, fun e he ↦ by simp only [shift, he, ↓reduceIte]⟩⟩
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]
/-- Corollary of Theorem 3 and Lemma 1: an orientable $3$-divisible weakly labelable closed surface
triangulation has exactly three distinct weak surface labelings (normalized off `IsEdge K`). -/
theorem ncard_isWeakSurfaceLabeling_eq_three (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {o : ι → ι → ι → Bool} (ho : IsCombOrientation K o)
    (hex : ∃ lam', IsWeakSurfaceLabeling K lam') :
    ({lam' : Sym2 ι → ZMod 3 |
        IsWeakSurfaceLabeling K lam' ∧ ∀ e, ¬ IsEdge K e → lam' e = 0}).ncard = 3 := by
  obtain ⟨_, hlam'⟩ := hex; obtain ⟨lam₀, hlam₀, _, _⟩ := hlam'.exists_isSurfaceLabeling hK hdiv ho
  exact ((Nat.card_coe_set_eq _).symm.trans
    (Nat.card_congr (surfaceLabelingEquivWeakSurfaceLabeling hK hdiv ho)).symm).trans
    ((Nat.card_coe_set_eq _).trans (ncard_isSurfaceLabeling_eq_three hK ho ⟨lam₀, hlam₀⟩))
private lemma weak_agree_of_shared_zero (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam₁ lam₂} (h₁ : IsWeakSurfaceLabeling K lam₁)
    (h₂ : IsWeakSurfaceLabeling K lam₂) {u₀ v₀ : ι} (huv₀ : K.oneSkeleton.Adj u₀ v₀)
    (h01 : lam₁ s(u₀, v₀) = 0) (h02 : lam₂ s(u₀, v₀) = 0) :
    ∀ e : Sym2 ι, IsEdge K e → lam₁ e = lam₂ e := by
  classical
  have hat_zero u v (huv : K.oneSkeleton.Adj u v) (ha1 : lam₁ s(u, v) = 0)
      (ha2 : lam₂ s(u, v) = 0) w (huw : K.oneSkeleton.Adj u w) : lam₁ s(u, w) = lam₂ s(u, w) := by
    obtain ⟨c, hc⟩ := exists_isLinkCycleEnum hK u
    obtain ⟨r₁, hr₁⟩ := h₁.2 u (three_le_link hK u) c hc
    obtain ⟨r₂, hr₂⟩ := h₂.2 u (three_le_link hK u) c hc
    obtain ⟨iv, hiv⟩ := link_mem_range hc huv; obtain ⟨iw, hiw⟩ := link_mem_range hc huw
    have hr : r₁ = r₂ := Fin.ext (((hr₁ iv).mp (hiv ▸ ha1)).symm.trans ((hr₂ iv).mp (hiv ▸ ha2)))
    rw [← hiw]; have h0iff : lam₁ s(u, c iw) = 0 ↔ lam₂ s(u, c iw) = 0 := by rw [hr₁ iw, hr₂ iw, hr]
    rcases h₁.1 _ (isEdge_sym2_iff.mpr (hc.adj_vert iw)) with h0 | h1
    · rw [h0, h0iff.mp h0]
    · rw [h1, (h₂.1 _ (isEdge_sym2_iff.mpr (hc.adj_vert iw))).resolve_left fun h ↦
        absurd (h1.symm.trans (h0iff.mpr h)) (by decide)]
  have hstep u v (huv : K.oneSkeleton.Adj u v)
      (hu : ∀ w, K.oneSkeleton.Adj u w → lam₁ s(u, w) = lam₂ s(u, w)) :
      ∀ w, K.oneSkeleton.Adj v w → lam₁ s(v, w) = lam₂ s(v, w) := by
    obtain ⟨w₁, w₂, hwne, h1u, h1v, h2u, h2v, hm₁, hm₂, _⟩ := hK.exists_two_triangles_of_edge huv
    have htri w (hwu : w ≠ u) (hwv : w ≠ v) (hmem : ({u, v, w} : Finset ι) ∈ K) :
        lam₁ s(v, w) = lam₂ s(v, w) := by
      have h_uv := hu v huv; have h_uw := hu w (edge_adj_of_tri hwu.symm (by rwa [tri_swap23]))
      have hne10 : (1 : ZMod 3) ≠ 0 := by decide
      rcases h₁.triangle_labels hK hdiv huv.ne hwv.symm hwu.symm hmem with
        ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
        rcases h₂.triangle_labels hK hdiv huv.ne hwv.symm hwu.symm hmem with
          ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ <;>
        first | exact b1.trans b2.symm | exact absurd (a2.symm.trans (h_uv.symm.trans a1)) hne10
              | exact absurd (a1.symm.trans (h_uv.trans a2)) hne10
              | exact absurd (c1.symm.trans (h_uw.trans c2)) hne10
              | exact absurd (c2.symm.trans (h_uw.symm.trans c1)) hne10
    have hvu : lam₁ s(v, u) = lam₂ s(v, u) := by simpa [Sym2.eq_swap] using hu v huv
    rcases weak_two_tris_at_vert hK hdiv h₁ huv.ne.symm h1u.symm h1v.symm h2u.symm h2v.symm hwne
      (by rwa [tri_swap12]) (by rwa [tri_swap12]) with ⟨h0, _, _⟩ | ⟨_, h0, _⟩ | ⟨_, _, h0⟩
    · exact hat_zero v w₁ (edge_adj_of_tri h1v.symm (by rwa [tri_cyc])) h0
        ((htri w₁ h1u h1v hm₁).symm.trans h0)
    · exact hat_zero v u huv.symm h0 (hvu.symm.trans h0)
    · exact hat_zero v w₂ (edge_adj_of_tri h2v.symm (by rwa [tri_cyc])) h0
        ((htri w₂ h2u h2v hm₂).symm.trans h0)
  have hwalk : ∀ {a b : ι} (_ : K.oneSkeleton.Walk a b),
      (∀ x, K.oneSkeleton.Adj a x → lam₁ s(a, x) = lam₂ s(a, x)) →
      ∀ x, K.oneSkeleton.Adj b x → lam₁ s(b, x) = lam₂ s(b, x) := fun p ↦ by
    induction p with | nil => exact id | cons hab _ ih => exact fun ha ↦ ih (hstep _ _ hab ha)
  intro e he; obtain ⟨u, v, rfl, huv⟩ := isEdge_iff.mp he
  obtain ⟨p⟩ := hK.isSurfaceTriangulation.oneSkeleton_connected u₀ u
  exact hwalk p (hat_zero u₀ v₀ huv₀ h01 h02) v huv
/-- **Non-orientable uniqueness remark** (`main.tex`, line 187):
On a non-orientable $3$-divisible closed surface triangulation, any two weak surface labelings
agree on every edge of `K`. -/
theorem isWeakSurfaceLabeling_unique_of_not_isCombinatoriallyOrientable
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
    (hno : ¬ K.IsCombinatoriallyOrientable) {lam₁ lam₂ : Sym2 ι → ZMod 3}
    (h₁ : IsWeakSurfaceLabeling K lam₁) (h₂ : IsWeakSurfaceLabeling K lam₂) :
    ∀ e : Sym2 ι, IsEdge K e → lam₁ e = lam₂ e := by
  classical
  by_contra hne; push Not at hne; obtain ⟨e₀, he₀, hdiff₀⟩ := hne
  have hno0 e (he : IsEdge K e) : ¬ (lam₁ e = 0 ∧ lam₂ e = 0) := fun ⟨h01, h02⟩ ↦
    let ⟨_, _, h, huv⟩ := isEdge_iff.mp he
    hdiff₀ (weak_agree_of_shared_zero hK hdiv h₁ h₂ huv (h ▸ h01) (h ▸ h02) e₀ he₀)
  have hno0_t {a b c} (hab : a ≠ b) (hm : ({a, b, c} : Finset ι) ∈ K) :=
    hno0 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri hab hm))
  let f : Sym2 ι → ZMod 3 := fun e ↦ if lam₁ e = 0 then 0 else if lam₂ e = 0 then 1 else 2
  have hft e₁ e₂ e₃ (h01 : ¬ (lam₁ e₁ = 0 ∧ lam₂ e₁ = 0)) (h02 : ¬ (lam₁ e₂ = 0 ∧ lam₂ e₂ = 0))
      (h03 : ¬ (lam₁ e₃ = 0 ∧ lam₂ e₃ = 0))
      (ht₁ : (lam₁ e₁ = 0 ∧ lam₁ e₂ = 1 ∧ lam₁ e₃ = 1) ∨ (lam₁ e₁ = 1 ∧ lam₁ e₂ = 0 ∧ lam₁ e₃ = 1) ∨
        (lam₁ e₁ = 1 ∧ lam₁ e₂ = 1 ∧ lam₁ e₃ = 0))
      (ht₂ : (lam₂ e₁ = 0 ∧ lam₂ e₂ = 1 ∧ lam₂ e₃ = 1) ∨ (lam₂ e₁ = 1 ∧ lam₂ e₂ = 0 ∧ lam₂ e₃ = 1) ∨
        (lam₂ e₁ = 1 ∧ lam₂ e₂ = 1 ∧ lam₂ e₃ = 0)) : f e₁ ≠ f e₂ ∧ f e₂ ≠ f e₃ ∧ f e₁ ≠ f e₃ := by
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    rcases ht₁ with ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ | ⟨a1, b1, c1⟩ <;>
      rcases ht₂ with ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ | ⟨a2, b2, c2⟩ <;>
      simp only [f, a1, b1, c1, a2, b2, c2, h10, ↓reduceIte] <;>
      first | decide | exact absurd ⟨by assumption, by assumption⟩ h01
            | exact absurd ⟨by assumption, by assumption⟩ h02
            | exact absurd ⟨by assumption, by assumption⟩ h03
  have hf_tri a b c (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hm : ({a, b, c} : Finset ι) ∈ K) :=
    hft _ _ _ (hno0_t hab hm) (hno0_t hbc (by rwa [tri_cyc])) (hno0_t hac (by rwa [tri_swap23]))
      (h₁.triangle_labels hK hdiv hab hbc hac hm) (h₂.triangle_labels hK hdiv hab hbc hac hm)
  have htri3 (x y z : ZMod 3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
      (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 1) := by
    rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl <;>
      rcases zmod3_cases z with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz
            | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  let o : ι → ι → ι → Bool := fun a b c ↦ decide (f s(b, c) = f s(a, b) + 1)
  refine hno ((isCombinatoriallyOrientable_iff_exists_isCombOrientation K).mpr ⟨o,
    isCombOrientation_iff.mpr ⟨fun a b c hab hbc hac ⟨σ, hσ, hset⟩ ↦ ?_,
      fun a b c d hab hac hbc had hbd hcd ⟨σ, hσ, hs⟩ ⟨τ, hτ, ht⟩ ↦ ?_⟩⟩)
  · obtain ⟨h1, h2, h3⟩ := hf_tri a b c hab hbc hac
      ((Finset.coe_injective (by simpa using hset) : σ = {a, b, c}) ▸ hσ)
    simp only [o, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := c) (b := b)]
    rcases htri3 _ _ _ h1 h2 h3 with ⟨hy, hz⟩ | ⟨hy, hz⟩ <;>
      rcases zmod3_cases (f s(a, b)) with hx | hx | hx <;> simp only [hy, hz, hx] <;> decide
  · have hmc : ({a, b, c} : Finset ι) ∈ K :=
      (Finset.coe_injective (by simpa using hs) : σ = {a, b, c}) ▸ hσ
    have hmd : ({a, b, d} : Finset ι) ∈ K :=
      (Finset.coe_injective (by simpa using ht) : τ = {a, b, d}) ▸ hτ
    obtain ⟨hc1, hc2, hc3⟩ := hf_tri a b c hab hbc hac hmc
    obtain ⟨hd1, hd2, hd3⟩ := hf_tri a b d hab hbd had hmd
    have hne_ac_ad : f s(a, c) ≠ f s(a, d) := (hft _ _ _ (hno0_t hac (by rwa [tri_swap23]))
      (hno0_t hab hmc) (hno0_t had (by rwa [tri_swap23]))
      (weak_two_tris_at_vert hK hdiv h₁ hab hbc hac hbd had hcd hmc hmd)
      (weak_two_tris_at_vert hK hdiv h₂ hab hbc hac hbd had hcd hmc hmd)).2.2
    simp only [o]
    rcases htri3 _ _ _ hc1 hc2 hc3 with ⟨hy₁, hz₁⟩ | ⟨hy₁, hz₁⟩ <;>
      rcases htri3 _ _ _ hd1 hd2 hd3 with ⟨hy₂, hz₂⟩ | ⟨hy₂, hz₂⟩ <;>
      first | exact absurd (hz₁.trans hz₂.symm) hne_ac_ad
            | (rcases zmod3_cases (f s(a, b)) with hx | hx | hx <;>
                simp only [hy₁, hy₂, hx] <;> decide)
end CountingAndUniqueness

/-! ### 4. Closed Path Labelings (Definition 4 and Lemma 2) -/
section PathLabelings
variable {ι : Type*} {K : AbstractSimplicialComplex ι}
/-- **Definition 4** (`main.tex`, lines 191--195):
A **path labeling** along a walk `p` in an oriented surface `(K, o)` satisfies the surface labeling
condition at every vertex visited by `p`. -/
def IsPathLabeling (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {u v : ι}
    (p : K.oneSkeleton.Walk u v) (lam : Sym2 ι → ZMod 3) : Prop :=
  ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsOrientedLinkEnum K o x hm c →
    ∃ a : ZMod 3, ∀ i : Fin m, lam s(x, c i) = a + (i.val : ZMod 3)
theorem isPathLabeling_def (K : AbstractSimplicialComplex ι) (o : ι → ι → ι → Bool) {u v : ι}
    (p : K.oneSkeleton.Walk u v) (lam : Sym2 ι → ZMod 3) :
    IsPathLabeling K o p lam ↔ ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι),
      IsOrientedLinkEnum K o x hm c →
        ∃ a : ZMod 3, ∀ i : Fin m, lam s(x, c i) = a + (i.val : ZMod 3) := by rfl
@[simp, grind =] theorem isPathLabeling_iff {o : ι → ι → ι → Bool} {u v : ι}
    {p : K.oneSkeleton.Walk u v} {lam : Sym2 ι → ZMod 3} :
    IsPathLabeling K o p lam ↔ ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι),
      IsOrientedLinkEnum K o x hm c →
        ∃ a : ZMod 3, ∀ i : Fin m, lam s(x, c i) = a + (i.val : ZMod 3) := by rfl
/-- **Definition 4** (`main.tex`, lines 191--195):
A **weak path labeling** along a walk `p` in `K` takes values in `{0, 1}` on edges incident to
vertices of `p` and satisfies the weak surface labeling condition at every vertex visited by `p`. -/
def IsWeakPathLabeling (K : AbstractSimplicialComplex ι) {u v : ι}
    (p : K.oneSkeleton.Walk u v) (lam : Sym2 ι → ZMod 3) : Prop :=
  (∀ x ∈ p.support, ∀ w : ι, K.oneSkeleton.Adj x w → lam s(x, w) = 0 ∨ lam s(x, w) = 1) ∧
    ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K x hm c →
      ∃ r : Fin 3, ∀ i : Fin m, lam s(x, c i) = 0 ↔ i.val % 3 = r.val
theorem isWeakPathLabeling_def (K : AbstractSimplicialComplex ι) {u v : ι}
    (p : K.oneSkeleton.Walk u v) (lam : Sym2 ι → ZMod 3) :
    IsWeakPathLabeling K p lam ↔
      (∀ x ∈ p.support, ∀ w : ι, K.oneSkeleton.Adj x w → lam s(x, w) = 0 ∨ lam s(x, w) = 1) ∧
        ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K x hm c →
          ∃ r : Fin 3, ∀ i : Fin m, lam s(x, c i) = 0 ↔ i.val % 3 = r.val := by rfl
@[simp, grind =] theorem isWeakPathLabeling_iff {u v : ι} {p : K.oneSkeleton.Walk u v}
    {lam : Sym2 ι → ZMod 3} :
    IsWeakPathLabeling K p lam ↔
      (∀ x ∈ p.support, ∀ w : ι, K.oneSkeleton.Adj x w → lam s(x, w) = 0 ∨ lam s(x, w) = 1) ∧
        ∀ x ∈ p.support, ∀ {m : ℕ} (hm : 3 ≤ m) (c : Fin m → ι), IsLinkCycleEnum K x hm c →
          ∃ r : Fin 3, ∀ i : Fin m, lam s(x, c i) = 0 ↔ i.val % 3 = r.val := by rfl
/-- On a finite connected closed surface triangulation, there exists a closed walk based at `v₀`
passing through every vertex of `K`. -/
theorem exists_closedWalk_covering_all_vertices (hK : K.IsClosedSurfaceTriangulation) (v₀ : ι) :
    ∃ p : K.oneSkeleton.Walk v₀ v₀, ∀ v : ι, v ∈ p.support := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ : Fintype ι := Fintype.ofFinite ι
  have hlist : ∀ l : List ι, ∃ p : K.oneSkeleton.Walk v₀ v₀, ∀ v ∈ l, v ∈ p.support := fun l ↦ by
    induction l with
    | nil => exact ⟨.nil, by simp⟩
    | cons v _ ih =>
      obtain ⟨q, hq⟩ := ih; obtain ⟨w⟩ := hK.isSurfaceTriangulation.oneSkeleton_connected v₀ v
      exact ⟨q.append (w.append w.reverse), fun x hx ↦ by
        rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff]
        exact (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inl (h ▸ w.end_mem_support)))
          (fun h ↦ Or.inl (hq x h))⟩
  obtain ⟨p, hp⟩ := hlist Finset.univ.toList
  exact ⟨p, fun v ↦ hp v (Finset.mem_toList.mpr (Finset.mem_univ v))⟩
/-- **Lemma 2** (`main.tex`, lines 197--199):
A finite connected closed surface triangulation admits a weak surface labeling iff every closed
walk based at `v₀` admits a weak path labeling. -/
theorem exists_isWeakSurfaceLabeling_iff_forall_closedWalk (hK : K.IsClosedSurfaceTriangulation)
    (v₀ : ι) : (∃ lam, IsWeakSurfaceLabeling K lam) ↔
      ∀ p : K.oneSkeleton.Walk v₀ v₀, ∃ lam, IsWeakPathLabeling K p lam :=
  ⟨fun ⟨lam, hlam⟩ _ ↦ ⟨lam, fun _ _ _ hxw ↦ hlam.1 _ (isEdge_sym2_iff.mpr hxw),
      fun x _ _ hm c hc ↦ hlam.2 x hm c hc⟩, fun hall ↦ by
    obtain ⟨p, hp⟩ := exists_closedWalk_covering_all_vertices hK v₀
    obtain ⟨lam, hval, hloc⟩ := hall p
    exact ⟨lam, fun e he ↦ let ⟨u, v, h, huv⟩ := isEdge_iff.mp he; h ▸ hval u (hp u) v huv,
      fun v _ hm c hc ↦ hloc v (hp v) hm c hc⟩⟩
/-- Oriented companion of Lemma 2: an oriented closed surface triangulation admits a surface
labeling iff every closed walk based at `v₀` admits a path labeling. -/
theorem exists_isSurfaceLabeling_iff_forall_closedWalk (hK : K.IsClosedSurfaceTriangulation)
    {o : ι → ι → ι → Bool} (v₀ : ι) : (∃ lam, IsSurfaceLabeling K o lam) ↔
      ∀ p : K.oneSkeleton.Walk v₀ v₀, ∃ lam, IsPathLabeling K o p lam :=
  ⟨fun ⟨lam, hlam⟩ _ ↦ ⟨lam, fun x _ _ hm c hc ↦ hlam x hm c hc⟩, fun hall ↦ by
    obtain ⟨p, hp⟩ := exists_closedWalk_covering_all_vertices hK v₀; obtain ⟨lam, hlam⟩ := hall p
    exact ⟨lam, fun v _ hm c hc ↦ hlam v (hp v) hm c hc⟩⟩
end PathLabelings

/-! ### 5. Constructing $2$-Circuits (Lemma 3) and $2$-Circuit Decompositions (Theorem 4) -/
section CircuitsAndDecompositions
variable {ι : Type*}
namespace CyclicVertexSeq
/-- Cyclic shift of a cyclic vertex sequence by `k` positions. -/
@[expose] def shift (c : CyclicVertexSeq ι) (k : ℕ) : CyclicVertexSeq ι :=
  ⟨c.len, c.len_pos, fun i ↦ c.vert (c.step i k)⟩
@[simp, grind =] theorem shift_len (c : CyclicVertexSeq ι) (k : ℕ) : (c.shift k).len = c.len := rfl
@[simp, grind =] theorem shift_vert (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.len) :
    (c.shift k).vert i = c.vert (c.step i k) := rfl
theorem shift_window (c : CyclicVertexSeq ι) (k r : ℕ) (i : Fin (c.shift k).len) :
    (c.shift k).window r i = c.window r (c.step i k) := by
  have heq t : c.step (c.step i k) t = c.step (c.step i t) k := Fin.ext <| by
    change ((i.val + k) % c.len + t) % c.len = ((i.val + t) % c.len + k) % c.len
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  ext x; rw [mem_window_iff, mem_window_iff]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h ▸ congrArg c.vert (heq t)⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, h ▸ congrArg c.vert (heq t).symm⟩⟩
theorem reverse_window (c : CyclicVertexSeq ι) (k : ℕ) (i : Fin c.reverse.len) :
    c.reverse.window k i = c.window k ⟨c.len - 1 - (i.val + k) % c.len,
      by have := Nat.mod_lt (i.val + k) c.len_pos; omega⟩ := by
  have hlen := c.len_pos
  have hidx r (hr : r ≤ k) : (c.len - 1 - (i.val + k) % c.len + (k - r)) % c.len =
      c.len - 1 - (i.val + r) % c.len :=
    eq_of_zmod_eq (Nat.mod_lt _ hlen) (by have := Nat.mod_lt (i.val + r) hlen; omega) <| by
      rw [natCast_mod_eq, Nat.cast_add, natCast_sub_one_sub (Nat.mod_lt _ hlen), natCast_mod_eq,
        Nat.cast_sub hr, natCast_sub_one_sub (Nat.mod_lt _ hlen), natCast_mod_eq,
        Nat.cast_add, Nat.cast_add]; ring
  ext x; rw [mem_window_iff, mem_window_iff]
  exact ⟨fun ⟨r, hr, hx⟩ ↦ ⟨k - r, by omega, hx ▸ congrArg c.vert
      (Fin.ext (by simpa [step_val] using hidx r (by omega)))⟩,
    fun ⟨s, hs, hx⟩ ↦ ⟨k - s, by omega, by
      have h := hidx (k - s) (by omega); rw [Nat.sub_sub_self (by omega)] at h
      exact hx ▸ congrArg c.vert (Fin.ext (by simpa [step_val] using h.symm))⟩⟩
/-- Equivalence of cyclic vertex sequences up to cyclic shift and reversal. -/
def ShiftOrReverse (c₁ c₂ : CyclicVertexSeq ι) : Prop :=
  ∃ k : ℕ, c₂ = c₁.shift k ∨ c₂ = c₁.reverse.shift k
theorem shiftOrReverse_def (c₁ c₂ : CyclicVertexSeq ι) :
    c₁.ShiftOrReverse c₂ ↔ ∃ k : ℕ, c₂ = c₁.shift k ∨ c₂ = c₁.reverse.shift k := by rfl
@[simp, grind =] theorem shiftOrReverse_iff {c₁ c₂ : CyclicVertexSeq ι} :
    c₁.ShiftOrReverse c₂ ↔ ∃ k : ℕ, c₂ = c₁.shift k ∨ c₂ = c₁.reverse.shift k := by rfl
theorem ShiftOrReverse.range_window_eq {c₁ c₂ : CyclicVertexSeq ι} (h : c₁.ShiftOrReverse c₂)
    (r : ℕ) : Set.range (c₂.window r) = Set.range (c₁.window r) := by
  obtain ⟨k, rfl | rfl⟩ := h <;> (ext σ; simp only [Set.mem_range])
  · exact ⟨fun ⟨i, hi⟩ ↦ ⟨c₁.step i k, (shift_window c₁ k r i).symm.trans hi⟩, fun ⟨j, hj⟩ ↦
      ⟨⟨(j.val + c₁.len - k % c₁.len) % c₁.len, Nat.mod_lt _ c₁.len_pos⟩,
        (shift_window c₁ k r _).trans (hj ▸ congrArg _ (Fin.ext (mod_inv_add c₁.len_pos j.isLt)))⟩⟩
  · refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, (reverse_window c₁ r _).symm.trans
        ((shift_window c₁.reverse k r i).symm.trans hi)⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    let t : Fin (c₁.reverse.shift k).len :=
      ⟨(c₁.len - 1 - j.val + c₁.len - (k + r) % c₁.len) % c₁.len, Nat.mod_lt _ c₁.len_pos⟩
    refine ⟨t, ((shift_window c₁.reverse k r t).trans (reverse_window c₁ r _)).trans
      (hj ▸ congrArg _ (Fin.ext ?_))⟩
    have hjlt := j.isLt
    have h1 := mod_inv_add (b := k + r) c₁.len_pos (show c₁.len - 1 - j.val < c₁.len by omega)
    rw [← add_assoc, ← Nat.mod_add_mod] at h1
    change c₁.len - 1 - (((t.val + k) % c₁.len + r) % c₁.len) = j.val
    dsimp only [t]; rw [h1]; omega
end CyclicVertexSeq
variable {K : AbstractSimplicialComplex ι}
private structure DirectedTri (K : AbstractSimplicialComplex ι) (lam : Sym2 ι → ZMod 3)
    [DecidableEq ι] where
  (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
  (mem : ({a, b, c} : Finset ι) ∈ K) (lab_ab : lam s(a, b) = 1) (lab_bc : lam s(b, c) = 1)
section DirectedTriHelpers
variable [DecidableEq ι] {lam : Sym2 ι → ZMod 3}
private lemma directedTri_ext {s₁ s₂ : DirectedTri K lam} (ha : s₁.a = s₂.a) (hb : s₁.b = s₂.b)
    (hc : s₁.c = s₂.c) : s₁ = s₂ := by cases s₁; cases s₂; cases ha; cases hb; cases hc; rfl
private def directedTriRev (s : DirectedTri K lam) : DirectedTri K lam :=
  ⟨s.c, s.b, s.a, s.hbc.symm, s.hab.symm, s.hac.symm, by rw [tri_swap12, tri_cyc]; exact s.mem,
    Sym2.eq_swap ▸ s.lab_bc, Sym2.eq_swap ▸ s.lab_ab⟩
private lemma directedTriRev_rev (s : DirectedTri K lam) : directedTriRev (directedTriRev s) = s :=
  directedTri_ext rfl rfl rfl
section DirectedTriNext
variable (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2)
  (hlam : IsWeakSurfaceLabeling K lam)
include hK hdiv hlam
private lemma directedTri_lab_ac (s : DirectedTri K lam) : lam s(s.a, s.c) = 0 := by
  have hne10 : (1 : ZMod 3) ≠ 0 := by decide
  rcases hlam.triangle_labels hK hdiv s.hab s.hbc s.hac s.mem with
    ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩ <;>
    first | exact h | exact absurd (s.lab_ab.symm.trans h) hne10
          | exact absurd (s.lab_bc.symm.trans h) hne10
private lemma directedTri_eq_or_rev {s₁ s₂ : DirectedTri K lam}
    (hset : ({s₁.a, s₁.b, s₁.c} : Finset ι) = {s₂.a, s₂.b, s₂.c}) :
    s₁ = s₂ ∨ s₁ = directedTriRev s₂ := by
  have h01 := directedTri_lab_ac hK hdiv hlam s₁; have hne10 : (1 : ZMod 3) ≠ 0 := by decide
  have hm x (hx : x ∈ ({s₁.a, s₁.b, s₁.c} : Finset ι)) : x = s₂.a ∨ x = s₂.b ∨ x = s₂.c := by
    rw [hset] at hx; simpa using hx
  rcases hm s₁.a (by simp) with ha | ha | ha <;> rcases hm s₁.c (by simp) with hc | hc | hc <;>
    rcases hm s₁.b (by simp) with hb | hb | hb <;>
    first | exact Or.inl (directedTri_ext ha hb hc) | exact Or.inr (directedTri_ext ha hb hc)
          | exact absurd (ha.trans hc.symm) s₁.hac | exact absurd (ha.trans hb.symm) s₁.hab
          | exact absurd (hb.trans hc.symm) s₁.hbc
          | (rw [ha, hc, s₂.lab_ab] at h01; exact absurd h01 hne10)
          | (rw [ha, hc, Sym2.eq_swap, s₂.lab_ab] at h01; exact absurd h01 hne10)
          | (rw [ha, hc, s₂.lab_bc] at h01; exact absurd h01 hne10)
          | (rw [ha, hc, Sym2.eq_swap, s₂.lab_bc] at h01; exact absurd h01 hne10)
private noncomputable def directedTriNext (s : DirectedTri K lam) : DirectedTri K lam :=
  let h := exists_unique_other_tri_vert hK s.hab s.hbc s.hac s.mem; have hd := h.choose_spec.1
  ⟨s.b, s.c, h.choose, s.hbc, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2, s.lab_bc, by
    have h0ca : lam s(s.c, s.a) = 0 := Sym2.eq_swap ▸ directedTri_lab_ac hK hdiv hlam s
    have hne10 : (1 : ZMod 3) ≠ 0 := by decide
    rcases weak_two_tris_at_vert hK hdiv hlam s.hbc.symm s.hab.symm s.hac.symm hd.2.1.symm
      hd.2.2.1.symm hd.1.symm (by rw [tri_swap12, tri_cyc]; exact s.mem)
      (by rw [tri_swap12]; exact hd.2.2.2) with ⟨_, _, h1⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
      first | exact h1 | exact absurd (h1.symm.trans h0ca) hne10⟩
private lemma directedTriNext_eq_iff (s t : DirectedTri K lam) :
    directedTriNext hK hdiv hlam s = t ↔ t.a = s.b ∧ t.b = s.c ∧ t.c ≠ s.a :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl,
      (exists_unique_other_tri_vert hK s.hab s.hbc s.hac s.mem).choose_spec.1.1⟩,
    fun ⟨ha, hb, hc⟩ ↦ directedTri_ext ha.symm hb.symm
      ((exists_unique_other_tri_vert hK s.hab s.hbc s.hac s.mem).choose_spec.2 t.c
        ⟨hc, ha ▸ t.hac.symm, hb ▸ t.hbc.symm, ha ▸ hb ▸ t.mem⟩).symm⟩
private lemma directedTriNext_rev_next (s : DirectedTri K lam) :
    directedTriNext hK hdiv hlam (directedTriRev (directedTriNext hK hdiv hlam s)) =
      directedTriRev s :=
  (directedTriNext_eq_iff hK hdiv hlam _ _).mpr
    ⟨rfl, rfl, (exists_unique_other_tri_vert hK s.hab s.hbc s.hac s.mem).choose_spec.1.1.symm⟩
private lemma directedTriNext_conj (m : ℕ) (t : DirectedTri K lam) :
    (directedTriNext hK hdiv hlam)^[m] (directedTriRev ((directedTriNext hK hdiv hlam)^[m] t)) =
      directedTriRev t := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply' _ m t, Function.iterate_succ_apply _ m,
      directedTriNext_rev_next, ih t]
private lemma directedTriNext_injective : Function.Injective (directedTriNext hK hdiv hlam) :=
  fun s₁ s₂ h ↦ by
    have hrev := (directedTriNext_rev_next hK hdiv hlam s₁).symm.trans
      (h ▸ directedTriNext_rev_next hK hdiv hlam s₂)
    rw [← directedTriRev_rev s₁, ← directedTriRev_rev s₂, hrev]
private lemma directedTriNext_iter_ne_rev (s : DirectedTri K lam) (k : ℕ) :
    (directedTriNext hK hdiv hlam)^[k] s ≠ directedTriRev s := fun hk ↦ by
  let f := directedTriNext hK hdiv hlam; have hfinj := directedTriNext_injective hK hdiv hlam
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : f^[m] (directedTriRev (f^[m] s)) = f^[m] (f^[m] s) := by
      rw [directedTriNext_conj, ← hk, Function.iterate_add_apply]
    exact (f^[m] s).hac (congrArg DirectedTri.a (hfinj.iterate m h1)).symm
  · have hmul : f (f^[m] (directedTriRev (f^[m] (f s)))) = f (f^[m] (f^[m] s)) := by
      rw [directedTriNext_conj, ← Function.iterate_succ_apply' f m (f^[m] s),
        ← Function.iterate_add_apply f (m + 1) m s, show m + 1 + m = 2 * m + 1 by omega, hk]
      exact directedTriNext_rev_next hK hdiv hlam s
    have h3 : f (f^[m] s) = directedTriRev (f^[m] s) := by
      rw [← Function.iterate_succ_apply' f m s, Function.iterate_succ_apply,
        ← hfinj.iterate m (hfinj hmul), directedTriRev_rev]
    exact (f^[m] s).hbc (congrArg DirectedTri.a h3)
end DirectedTriNext
end DirectedTriHelpers
private lemma iterate_mod_minimalPeriod {α : Type*} (f : α → α) (x : α) (k : ℕ) :
    f^[k % Function.minimalPeriod f x] x = f^[k] x := by
  have hmul : f^[Function.minimalPeriod f x * (k / Function.minimalPeriod f x)] x = x := by
    rw [mul_comm]; exact ((Function.isPeriodicPt_minimalPeriod f x).const_mul _).eq
  conv_rhs => rw [← Nat.div_add_mod k (Function.minimalPeriod f x), add_comm,
    Function.iterate_add_apply, hmul]
private lemma iterate_inj_lt_minimalPeriod {α : Type*} {f : α → α} (hf : Function.Injective f)
    {x : α} {i j : ℕ} (hi : i < Function.minimalPeriod f x) (hj : j < Function.minimalPeriod f x)
    (heq : f^[i] x = f^[j] x) : i = j := by
  have hle a b (hab : a < b) (hb : b < Function.minimalPeriod f x) (he : f^[a] x = f^[b] x) :
      False := by
    have hp : Function.IsPeriodicPt f (b - a) x :=
      hf.iterate a (by rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hab), he])
    have := hp.minimalPeriod_le (by omega); omega
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd heq (hle i j h hj)
  · rfl
  · exact absurd heq.symm (hle j i h hi)
private lemma window2_eq_triple [DecidableEq ι] (c : CyclicVertexSeq ι) (i : Fin c.len) :
    c.window 2 i = {c.vert i, c.vert (c.step i 1), c.vert (c.step i 2)} := by
  ext w; simp only [CyclicVertexSeq.mem_window_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨r, hr, h⟩ ↦ by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
        [exact Or.inl (by simpa using h.symm); exact Or.inr (Or.inl h.symm);
         exact Or.inr (Or.inr h.symm)],
    by rintro (rfl | rfl | rfl) <;>
        [exact ⟨0, by omega, by simp⟩; exact ⟨1, by omega, rfl⟩; exact ⟨2, by omega, rfl⟩]⟩
private lemma c2_ne {c : CyclicVertexSeq ι} (hc : IsKCircuit K 2 c) (i : Fin c.len) (r s : ℕ)
    (hr : r < 3 := by omega) (hs : s < 3 := by omega) (hrs : r ≠ s := by omega) :
    c.vert (c.step i r) ≠ c.vert (c.step i s) := fun h ↦ hrs (hc.step_injOn i hr hs h)
private lemma step_one_ne_self {c : CyclicVertexSeq ι} (hlen : 2 ≤ c.len) (i : Fin c.len) :
    c.step i 1 ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [CyclicVertexSeq.step_val] at hv; have := i.isLt
  by_cases h1 : i.val + 1 < c.len
  · rw [Nat.mod_eq_of_lt h1] at hv; omega
  · rw [show i.val + 1 = c.len by omega, Nat.mod_self] at hv; omega
private lemma dim_ge_two_of_closedSurface (hK : K.IsClosedSurfaceTriangulation) :
    ((2 : ℕ) : WithBot ℕ∞) ≤ K.dimension := by
  classical
  obtain ⟨v⟩ := hK.isSurfaceTriangulation.nonempty; obtain ⟨c, hc⟩ := exists_isLinkCycleEnum hK v
  have hm := three_le_link hK v; have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
  obtain ⟨h12, hv1, hv2, hmem⟩ := oneSkeleton_vertexLink_adj_iff.mp
    ((hc.2.2 ⟨0, hm0⟩ _).mpr ((cycAdj_iff_eq_next_or_prev hm0 ⟨0, hm0⟩ _).mpr (Or.inl rfl)))
  have hle := K.le_dimension hmem; rwa [card_triple hv1 h12 hv2] at hle
/-- **Lemma 3** (`main.tex`, lines 205--207):
Given a weak surface labeling `lam` on a $3$-divisible closed surface triangulation `K` and a
$2$-simplex `σ ∈ K`, there exists a $2$-circuit `c` containing `σ` whose consecutive edges all
satisfy `lam s(c.vert i, c.vert (c.step i 1)) ≠ 0`, and `c` is unique up to cyclic shift and
reversal. -/
theorem existsUnique_twoCircuit_of_isWeakSurfaceLabeling (hK : K.IsClosedSurfaceTriangulation)
    (hdiv : IsDivisibleInDim K 3 2) {lam : Sym2 ι → ZMod 3} (hlam : IsWeakSurfaceLabeling K lam)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = 3) :
    ∃ c : CyclicVertexSeq ι,
      IsKCircuit K 2 c ∧ σ ∈ Set.range (c.window 2) ∧
        (∀ i : Fin c.len, lam s(c.vert i, c.vert (c.step i 1)) ≠ 0) ∧
      ∀ c' : CyclicVertexSeq ι,
        IsKCircuit K 2 c' → σ ∈ Set.range (c'.window 2) →
          (∀ i : Fin c'.len, lam s(c'.vert i, c'.vert (c'.step i 1)) ≠ 0) →
          c.ShiftOrReverse c' := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite
  have _ : Finite (DirectedTri K lam) := Finite.of_injective
    (fun s : DirectedTri K lam ↦ (s.a, s.b, s.c)) fun _ _ h ↦ by
      simp only [Prod.mk.injEq] at h; exact directedTri_ext h.1 h.2.1 h.2.2
  let f := directedTriNext hK hdiv hlam; have hfinj := directedTriNext_injective hK hdiv hlam
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨s₀, hs₀_tri⟩ : ∃ s₀ : DirectedTri K lam, ({s₀.a, s₀.b, s₀.c} : Finset ι) = {x, y, z} := by
    rcases hlam.triangle_labels hK hdiv hxy hyz hxz hσ with ⟨_, h1, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, h2, _⟩
    · exact ⟨⟨y, z, x, hyz, hxz.symm, hxy.symm, by rwa [tri_cyc],
        h1, Sym2.eq_swap ▸ h2⟩, tri_cyc ..⟩
    · exact ⟨⟨z, x, y, hxz.symm, hxy, hyz.symm, by rwa [tri_cyc2],
        Sym2.eq_swap ▸ h2, h1⟩, tri_cyc2 ..⟩
    · exact ⟨⟨x, y, z, hxy, hyz, hxz, hσ, h1, h2⟩, rfl⟩
  let n := Function.minimalPeriod f s₀
  have hn_pos : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts s₀)
  have hia k : (f^[k + 1] s₀).a = (f^[k] s₀).b := by rw [Function.iterate_succ_apply']; rfl
  have hib k : (f^[k + 1] s₀).b = (f^[k] s₀).c := by rw [Function.iterate_succ_apply']; rfl
  let c : CyclicVertexSeq ι := ⟨n, hn_pos, fun i ↦ (f^[i.val] s₀).a⟩
  have hwin (i : Fin n) :
      c.window 2 i = {(f^[i.val] s₀).a, (f^[i.val] s₀).b, (f^[i.val] s₀).c} := by
    rw [window2_eq_triple, show c.vert (c.step i 1) = (f^[i.val] s₀).b by
        change (f^[(i.val + 1) % n] s₀).a = _; rw [iterate_mod_minimalPeriod, hia],
      show c.vert (c.step i 2) = (f^[i.val] s₀).c by
        change (f^[(i.val + 2) % n] s₀).a = _; rw [iterate_mod_minimalPeriod, hia, hib]]
  have hc_circ : IsKCircuit K 2 c := isKCircuit_iff.mpr ⟨dim_ge_two_of_closedSurface hK,
    fun i ↦ hwin i ▸ ⟨(f^[i.val] s₀).mem,
      card_triple (f^[i.val] s₀).hab (f^[i.val] s₀).hbc (f^[i.val] s₀).hac⟩,
    fun i j hij ↦ by
      rw [hwin i, hwin j] at hij
      rcases directedTri_eq_or_rev hK hdiv hlam hij with heq | hrev
      · exact Fin.ext (iterate_inj_lt_minimalPeriod hfinj i.isLt j.isLt heq)
      · exfalso; rcases le_or_gt i.val j.val with hle | hgt
        · exact directedTriNext_iter_ne_rev hK hdiv hlam (f^[i.val] s₀) (j.val - i.val) <| by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hrev, directedTriRev_rev]
        · exact directedTriNext_iter_ne_rev hK hdiv hlam (f^[j.val] s₀) (i.val - j.val) <| by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hrev]⟩
  refine ⟨c, hc_circ, ⟨⟨0, hn_pos⟩, (hwin ⟨0, hn_pos⟩).trans hs₀_tri⟩, fun i ↦ by
    change lam s((f^[i.val] s₀).a, (f^[(i.val + 1) % n] s₀).a) ≠ 0
    rw [iterate_mod_minimalPeriod, hia, (f^[i.val] s₀).lab_ab]; decide, fun c' hc' hσ' hnz' ↦ ?_⟩
  have hlen' := hc'.succ_le_len
  let stateOf (i : Fin c'.len) : DirectedTri K lam :=
    have h01 := by simpa using c2_ne hc' i 0 1
    have h12 := c2_ne hc' i 1 2; have h02 := by simpa using c2_ne hc' i 0 2
    have hm' := window2_eq_triple c' i ▸ hc'.window_mem i
    ⟨c'.vert i, c'.vert (c'.step i 1), c'.vert (c'.step i 2), h01, h12, h02, hm',
      (hlam.1 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri h01 hm'))).resolve_left (hnz' i),
      (hlam.1 _ (isEdge_sym2_iff.mpr (edge_adj_of_tri h12 (by rwa [tri_cyc])))).resolve_left
        (by simpa [CyclicVertexSeq.step_add] using hnz' (c'.step i 1))⟩
  have hstep_state i : stateOf (c'.step i 1) = f (stateOf i) :=
    ((directedTriNext_eq_iff hK hdiv hlam _ _).mpr ⟨rfl,
      by simp [stateOf, CyclicVertexSeq.step_add], fun h30 ↦
        step_one_ne_self (by omega) i (hc'.window_injective <| by
          rw [window2_eq_triple, window2_eq_triple, CyclicVertexSeq.step_add,
            show c'.vert (c'.step (c'.step i 1) 2) = c'.vert i from h30, tri_cyc])⟩).symm
  have hiter_state i r : stateOf (c'.step i r) = f^[r] (stateOf i) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ← ih, ← hstep_state, CyclicVertexSeq.step_add]
  obtain ⟨i₀, hi₀⟩ := hσ'
  have hstate_i₀ := directedTri_eq_or_rev hK hdiv hlam
    (show ({(stateOf i₀).a, (stateOf i₀).b, (stateOf i₀).c} : Finset ι) = {s₀.a, s₀.b, s₀.c} by
      rw [hs₀_tri, ← hi₀, window2_eq_triple])
  have hlen_eq : c'.len = Function.minimalPeriod f (stateOf i₀) := by
    have hper' : Function.IsPeriodicPt f c'.len (stateOf i₀) := by
      have := hiter_state i₀ c'.len
      rw [show c'.step i₀ c'.len = i₀ from
        Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])] at this; exact this.symm
    refine le_antisymm ?_ (hper'.minimalPeriod_le c'.len_pos)
    by_contra hlt; push Not at hlt; let m := Function.minimalPeriod f (stateOf i₀)
    have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts _)
    have hj := congrArg Fin.val (hc'.window_injective
      (show c'.window 2 (c'.step i₀ m) = c'.window 2 i₀ by
        rw [window2_eq_triple, window2_eq_triple]
        exact congrArg (fun s : DirectedTri K lam ↦ ({s.a, s.b, s.c} : Finset ι))
          ((hiter_state i₀ m).trans Function.iterate_minimalPeriod)))
    simp only [CyclicVertexSeq.step_val] at hj; have := i₀.isLt
    by_cases hsum : i₀.val + m < c'.len
    · rw [Nat.mod_eq_of_lt hsum] at hj; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hj; omega
  have hper_rev : Function.minimalPeriod f (directedTriRev s₀) = n :=
    let nr := Function.minimalPeriod f (directedTriRev s₀)
    le_antisymm
      ((show Function.IsPeriodicPt f n (directedTriRev s₀) by
        have h := directedTriNext_conj hK hdiv hlam n s₀; rwa [Function.iterate_minimalPeriod] at h
        ).minimalPeriod_le hn_pos)
      ((show Function.IsPeriodicPt f nr s₀ by
        have h := directedTriNext_conj hK hdiv hlam nr (directedTriRev s₀)
        rwa [Function.iterate_minimalPeriod, directedTriRev_rev] at h).minimalPeriod_le
        (Function.minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts _)))
  have hcj (hclen : c'.len = n) (j : Fin c'.len) :
      c'.vert j = (f^[(j.val + n - i₀.val) % n] (stateOf i₀)).a := by
    have hj : j.val < n := hclen ▸ j.isLt; have hi0 : i₀.val < n := hclen ▸ i₀.isLt
    have hs : c'.step i₀ ((j.val + n - i₀.val) % n) = j := Fin.ext <| by
      simp only [CyclicVertexSeq.step_val]
      exact (congrArg ((i₀.val + (j.val + n - i₀.val) % n) % ·) hclen).trans <| by
        rw [add_comm]; simpa [Nat.mod_eq_of_lt hi0] using mod_inv_add (b := i₀.val) hn_pos hj
    have := congrArg DirectedTri.a (hiter_state i₀ ((j.val + n - i₀.val) % n)); rwa [hs] at this
  have hseq_ext (c₂ : CyclicVertexSeq ι) (hlen : c'.len = c₂.len)
      (hvert : ∀ j : Fin c'.len, c'.vert j = c₂.vert ⟨j.val, hlen ▸ j.isLt⟩) : c' = c₂ := by
    cases c'; cases c₂; dsimp only at hlen hvert; subst hlen; exact congrArg _ (funext hvert)
  rcases hstate_i₀ with hs_eq | hs_rev
  · have hclen : c'.len = n := by rw [hlen_eq, hs_eq]
    refine ⟨(n - i₀.val) % n, Or.inl (hseq_ext _ hclen fun j ↦ ?_)⟩
    have hi0 : i₀.val < n := hclen ▸ i₀.isLt; rw [hcj hclen j, hs_eq]
    change (f^[(j.val + n - i₀.val) % n] s₀).a = (f^[(j.val + (n - i₀.val) % n) % n] s₀).a
    congr 2; rw [Nat.add_mod_mod]; congr 1; omega
  · have hclen : c'.len = n := by rw [hlen_eq, hs_rev, hper_rev]
    have hn3 : 3 ≤ n := hc_circ.succ_le_len
    have hrev_iter r : (f^[r] (directedTriRev s₀)).a = (f^[n - r % n + 2] s₀).a := by
      have hlt := Nat.mod_lt r hn_pos
      rw [← iterate_mod_minimalPeriod f (directedTriRev s₀) r, hper_rev]
      have hback : f^[r % n] (directedTriRev s₀) = directedTriRev (f^[n - r % n] s₀) := by
        have h1 := directedTriNext_conj hK hdiv hlam (r % n) (f^[n - r % n] s₀)
        rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt),
          Function.iterate_minimalPeriod] at h1
      rw [hback]; change (f^[n - r % n] s₀).c = (f^[n - r % n + 2] s₀).a; rw [hia, hib]
    refine ⟨(2 * n - i₀.val - 3) % n, Or.inr (hseq_ext _ hclen fun j ↦ ?_)⟩
    have hi0 : i₀.val < n := hclen ▸ i₀.isLt
    rw [hcj hclen j, hs_rev, hrev_iter, ← iterate_mod_minimalPeriod f s₀]
    change (f^[(n - (j.val + n - i₀.val) % n % n + 2) % n] s₀).a =
      (f^[n - 1 - (j.val + (2 * n - i₀.val - 3) % n) % n] s₀).a
    congr 2; rw [Nat.mod_mod]
    have hmr := Nat.mod_lt (j.val + n - i₀.val) hn_pos
    have hmk := Nat.mod_lt (j.val + (2 * n - i₀.val - 3) % n) hn_pos
    exact eq_of_zmod_eq (Nat.mod_lt _ hn_pos) (by omega) <| by
      rw [natCast_mod_eq, Nat.cast_add, Nat.cast_sub (le_of_lt hmr), ZMod.natCast_self,
        natCast_mod_eq, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
        natCast_sub_one_sub hmk, natCast_mod_eq, Nat.cast_add, natCast_mod_eq,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self]
      push_cast; ring
private lemma cycNext_iterate_val {m : ℕ} (hm0 : 0 < m) (k : Fin m) (t : ℕ) :
    ((cycNext hm0)^[t] k).val = (k.val + t) % m := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ t ih => rw [Function.iterate_succ_apply', cycNext_val, ih, Nat.mod_add_mod, add_assoc]
private lemma circuit_reverse_isKCircuit {k : ℕ} {c : CyclicVertexSeq ι} (hc : IsKCircuit K k c) :
    IsKCircuit K k c.reverse :=
  isKCircuit_iff.mpr ⟨hc.dim_ge,
    fun i ↦ c.reverse_window k i ▸ ⟨hc.window_mem _, hc.window_card _⟩,
    fun i j hij ↦ by
      rw [c.reverse_window, c.reverse_window] at hij
      have hv := congrArg Fin.val (hc.window_injective hij)
      have h1 := Nat.mod_lt (i.val + k) c.len_pos; have h2 := Nat.mod_lt (j.val + k) c.len_pos
      have hz := congrArg (Nat.cast (R := ZMod c.len))
        (show (i.val + k) % c.len = (j.val + k) % c.len by dsimp at hv; omega)
      simp only [natCast_mod_eq, Nat.cast_add] at hz
      exact Fin.ext (eq_of_zmod_eq (show i.val < c.len from i.isLt)
        (show j.val < c.len from j.isLt) (add_right_cancel hz))⟩
/-- **Theorem 4** (`main.tex`, lines 231--233):
A $3$-divisible closed surface triangulation `K` admits a $2$-circuit decomposition iff it admits
a weak surface labeling. -/
theorem exists_twoCircuitDecomposition_iff_exists_isWeakSurfaceLabeling
    (hK : K.IsClosedSurfaceTriangulation) (hdiv : IsDivisibleInDim K 3 2) :
    (∃ C : Set (CyclicVertexSeq ι), IsKCircuitDecomposition K 2 C) ↔
      ∃ lam : Sym2 ι → ZMod 3, IsWeakSurfaceLabeling K lam := by
  classical
  constructor
  · rintro ⟨C, hC⟩; obtain ⟨_, hCcirc, hCuniq⟩ := isKCircuitDecomposition_iff.mp hC
    let lam : Sym2 ι → ZMod 3 := fun e ↦
      if ∃ c ∈ C, ∃ i : Fin c.len, e = s(c.vert i, c.vert (c.step i 1)) then 1 else 0
    have hval e (_ : IsEdge K e) : lam e = 0 ∨ lam e = 1 := by
      by_cases h : ∃ c ∈ C, ∃ i : Fin c.len, e = s(c.vert i, c.vert (c.step i 1)) <;> simp [lam, h]
    have hstep1 c (hc : c ∈ C) (i : Fin c.len) : lam s(c.vert i, c.vert (c.step i 1)) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨c, hc, i, rfl⟩ h
    have hstep2 c (hc : c ∈ C) (i : Fin c.len) : lam s(c.vert i, c.vert (c.step i 2)) = 0 :=
      ite_eq_right_iff.mpr fun ⟨c', hc', j, heq⟩ ↦ False.elim <| by
        have hcirc := hCcirc c hc; have hcirc' := hCcirc c' hc'; have hlen' := hcirc'.succ_le_len
        let jp : Fin c'.len := c'.step j (c'.len - 1)
        have hjp1 : c'.step jp 1 = j := Fin.ext <| by
          rw [CyclicVertexSeq.step_add]; simp only [CyclicVertexSeq.step_val]
          rw [show c'.len - 1 + 1 = c'.len by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have hjp2 : c'.step jp 2 = c'.step j 1 := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, ← CyclicVertexSeq.step_add, hjp1]
        obtain ⟨_, _, _, _, _, _, _, _, _, huniq⟩ := hK.exists_two_triangles_of_edge
          (edge_adj_of_tri (by simpa using c2_ne hcirc' j 0 1)
            (window2_eq_triple c' j ▸ hcirc'.window_mem j))
        have hsub {a b : ι} {t : Finset ι} (ha : a ∈ t) (hb : b ∈ t) : ({a, b} : Finset ι) ⊆ t :=
          Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
        have hsub1 := hsub (a := c'.vert j) (b := c'.vert (c'.step j 1)) (t := c'.window 2 j)
          (by rw [window2_eq_triple]; simp) (by rw [window2_eq_triple]; simp)
        have hsub2 := hsub (a := c'.vert j) (b := c'.vert (c'.step j 1)) (t := c'.window 2 jp)
          (by rw [window2_eq_triple, hjp1]; simp) (by rw [window2_eq_triple, hjp2]; simp)
        have hsub_i : ({c'.vert j, c'.vert (c'.step j 1)} : Finset ι) ⊆ c.window 2 i := by
          have hw := window2_eq_triple c i
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hsub (by rw [hw, ← h1]; simp) (by rw [hw, ← h2]; simp)
          · exact hsub (by rw [hw, ← h2]; simp) (by rw [hw, ← h1]; simp)
        have hwin_eq : c.window 2 i = c'.window 2 j ∨ c.window 2 i = c'.window 2 jp := by
          have hne_tw : c'.window 2 j ≠ c'.window 2 jp := fun h ↦
            step_one_ne_self (by omega) jp (hjp1.trans (hcirc'.window_injective h))
          rcases huniq _ (hcirc'.window_mem j) (hcirc'.window_card j) hsub1 with h1 | h1 <;>
            rcases huniq _ (hcirc'.window_mem jp) (hcirc'.window_card jp) hsub2 with h2 | h2 <;>
            rcases huniq _ (hcirc.window_mem i) (hcirc.window_card i) hsub_i with h3 | h3 <;>
            first | exact absurd (h1.trans h2.symm) hne_tw
                  | exact Or.inl (h3.trans h1.symm) | exact Or.inr (h3.trans h2.symm)
        have hcc' : c = c' :=
          let hu := hCuniq (c.window 2 i) (hcirc.window_mem i) (hcirc.window_card i)
          (hu.choose_spec.2 c ⟨hc, ⟨i, rfl⟩⟩).trans
            (hu.choose_spec.2 c' ⟨hc', hwin_eq.elim (⟨j, ·.symm⟩) (⟨jp, ·.symm⟩)⟩).symm
        subst hcc'
        rcases hwin_eq with h | h
        · obtain rfl : i = j := hcirc.window_injective h
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;>
            [exact absurd h (c2_ne hcirc i 2 1);
              exact absurd (by simpa using h) (c2_ne hcirc i 0 1)]
        · obtain rfl : i = jp := hcirc.window_injective h; rw [← hjp2, ← hjp1] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
            [exact absurd (by simpa using h) (c2_ne hcirc jp 0 1);
              exact absurd (by simpa using h) (c2_ne hcirc jp 0 2)]
    refine ⟨lam, isWeakSurfaceLabeling_of_exists_enum hK hdiv hval fun v ↦ ?_⟩
    obtain ⟨d, hd⟩ := exists_isLinkCycleEnum hK v; have hm := three_le_link hK v
    have h3 := hd.three_dvd hK hdiv; have hm0 : 0 < (K.vertexLink v).vertices.ncard := by omega
    have hadv_dir k (c : CyclicVertexSeq ι) (hcirc : IsKCircuit K 2 c)
        (h1c : ∀ j : Fin c.len, lam s(c.vert j, c.vert (c.step j 1)) = 1)
        (h2c : ∀ j : Fin c.len, lam s(c.vert j, c.vert (c.step j 2)) = 0) (i : Fin c.len)
        (h0 : c.vert i = d k) (h1 : c.vert (c.step i 1) = d (cycNext hm0 k))
        (h2 : c.vert (c.step i 2) = v) :
        lam s(v, d (cycNext hm0 k)) = 1 ∧ lam s(v, d (cycNext hm0 (cycNext hm0 k))) = 1 ∧
        lam s(v, d (cycNext hm0 (cycNext hm0 (cycNext hm0 k)))) = 0 := by
      have hlen := hcirc.succ_le_len
      have hnext_other {j w} (hadjw : (K.vertexLink v).oneSkeleton.Adj (d (cycNext hm0 j)) w)
          (hwne : w ≠ d j) : d (cycNext hm0 (cycNext hm0 j)) = w := by
        obtain ⟨r, hr⟩ : w ∈ Set.range d := hd.2.1 ▸ mem_vertices_of_oneSkeleton_adj hadjw
        rcases (cycAdj_iff_eq_next_or_prev hm0 _ r).mp ((hd.2.2 _ r).mp (hr ▸ hadjw)) with rfl | rfl
        · exact hr
        · rw [cycPrev_cycNext] at hr; exact absurd hr.symm hwne
      let ip1 := c.step i 1; let ip2 := c.step i 2
      have h11 : c.step ip1 1 = ip2 := CyclicVertexSeq.step_add ..
      have h12 : c.step ip1 2 = c.step ip2 1 :=
        (CyclicVertexSeq.step_add c i 1 2).trans (CyclicVertexSeq.step_add c i 2 1).symm
      have hd2 : d (cycNext hm0 (cycNext hm0 k)) = c.vert (c.step ip2 1) := hnext_other
        (h1 ▸ oneSkeleton_vertexLink_adj_iff.mpr ⟨by simpa [h12] using c2_ne hcirc ip1 0 2,
          by rw [← h2]; change c.vert ip2 ≠ c.vert ip1; rw [← h11]; simpa using c2_ne hcirc ip1 1 0,
          by rw [← h2]; change c.vert ip2 ≠ c.vert (c.step ip2 1); rw [← h12, ← h11]
             exact c2_ne hcirc ip1 1 2,
          by rw [show ({v, c.vert ip1, c.vert (c.step ip2 1)} : Finset ι) = c.window 2 ip1 by
               rw [window2_eq_triple, h11, h12, ← h2]; ext; simp; tauto]
             exact hcirc.window_mem ip1⟩)
        (h0 ▸ fun h ↦ step_one_ne_self (by omega) i (hcirc.window_injective <| by
          rw [window2_eq_triple, window2_eq_triple, h11, h12, h]; ext; simp; tauto))
      have hd3 : d (cycNext hm0 (cycNext hm0 (cycNext hm0 k))) = c.vert (c.step ip2 2) :=
        hnext_other (hd2 ▸ oneSkeleton_vertexLink_adj_iff.mpr ⟨c2_ne hcirc ip2 1 2,
          by rw [← h2]; simpa using c2_ne hcirc ip2 0 1,
          by rw [← h2]; simpa using c2_ne hcirc ip2 0 2,
          by rw [← h2, ← window2_eq_triple]; exact hcirc.window_mem ip2⟩)
        (h1 ▸ fun h ↦ step_one_ne_self (by omega) ip1 (hcirc.window_injective <| by
          rw [h11, window2_eq_triple, window2_eq_triple, h11, h12, h]; ext; simp; tauto))
      exact ⟨by rw [← h1, ← h2, Sym2.eq_swap]; change lam s(c.vert ip1, c.vert ip2) = 1
                rw [← h11]; exact h1c ip1,
        by rw [hd2, ← h2]; exact h1c ip2, by rw [hd3, ← h2]; exact h2c ip2⟩
    have hadv k (hk0 : lam s(v, d k) = 0) :
        lam s(v, d (cycNext hm0 k)) = 1 ∧ lam s(v, d (cycNext hm0 (cycNext hm0 k))) = 1 ∧
        lam s(v, d (cycNext hm0 (cycNext hm0 (cycNext hm0 k)))) = 0 := by
      obtain ⟨hkn, hvk, hvkn, hmem_tri⟩ := oneSkeleton_vertexLink_adj_iff.mp
        ((hd.2.2 k _).mpr ((cycAdj_iff_eq_next_or_prev hm0 k _).mpr (Or.inl rfl)))
      obtain ⟨c, ⟨hcC, i, hi⟩, _⟩ := hCuniq _ hmem_tri (card_triple hvk hkn hvkn)
      have hcirc := hCcirc c hcC; have hne10 : (1 : ZMod 3) ≠ 0 := by decide
      have hmem_w x (hx : x ∈ ({v, d k, d (cycNext hm0 k)} : Finset ι)) :
          x = c.vert i ∨ x = c.vert (c.step i 1) ∨ x = c.vert (c.step i 2) := by
        have : x ∈ c.window 2 i := hi ▸ hx; rw [window2_eq_triple] at this; simpa using this
      have hpair : (v = c.vert i ∧ d k = c.vert (c.step i 2)) ∨
          (v = c.vert (c.step i 2) ∧ d k = c.vert i) := by
        have hs12 : c.step i 2 = c.step (c.step i 1) 1 := by rw [CyclicVertexSeq.step_add]
        rcases hmem_w v (by simp) with hv | hv | hv <;>
          rcases hmem_w (d k) (by simp) with hd' | hd' | hd' <;>
          first | exact Or.inl ⟨hv, hd'⟩ | exact Or.inr ⟨hv, hd'⟩
                | exact absurd (hv.trans hd'.symm) hvk
                | (rw [hv, hd', hstep1 c hcC i] at hk0; exact absurd hk0 hne10)
                | (rw [hv, hd', Sym2.eq_swap, hstep1 c hcC i] at hk0; exact absurd hk0 hne10)
                | (rw [hv, hd', hs12, hstep1 c hcC _] at hk0; exact absurd hk0 hne10)
                | (rw [hv, hd', Sym2.eq_swap, hs12, hstep1 c hcC _] at hk0; exact absurd hk0 hne10)
      have hdn : c.vert (c.step i 1) = d (cycNext hm0 k) := by
        rcases hpair with ⟨hv, hdk⟩ | ⟨hv, hdk⟩ <;>
          rcases hmem_w (d (cycNext hm0 k)) (by simp) with h | h | h <;>
          first | exact h.symm | exact absurd (h.trans hv.symm) hvkn.symm
                | exact absurd (h.trans hdk.symm) hkn.symm
      rcases hpair with ⟨hv, hdk⟩ | ⟨hv, hdk⟩
      · let idx (j : Fin c.reverse.len) (r : ℕ) : Fin c.len :=
          ⟨c.len - 1 - (j.val + r) % c.len, by have := Nat.mod_lt (j.val + r) c.len_pos; omega⟩
        have hrev_pair (j : Fin c.reverse.len) (r : ℕ) :
            s(c.reverse.vert j, c.reverse.vert (c.reverse.step j r)) =
              s(c.vert (idx j r), c.vert (c.step (idx j r) r)) := by
          have hs : c.step (idx j r) r =
              ⟨c.len - 1 - j.val, by have hj : j.val < c.len := j.isLt; omega⟩ :=
            Fin.ext <| eq_of_zmod_eq (Nat.mod_lt _ c.len_pos)
              (by have hj : j.val < c.len := j.isLt; omega) <| by
                simp only [CyclicVertexSeq.step_val, idx, natCast_mod_eq, Nat.cast_add,
                  natCast_sub_one_sub (Nat.mod_lt _ c.len_pos),
                  natCast_sub_one_sub (show j.val < c.len from j.isLt)]; ring
          rw [hs, Sym2.eq_swap]; rfl
        let ir : Fin c.reverse.len := idx i 2
        have hir_val r (hr : r ≤ 2) :
            c.len - 1 - (ir.val + r) % c.len = (i.val + (2 - r)) % c.len :=
          eq_of_zmod_eq (by have := Nat.mod_lt (ir.val + r) c.len_pos; omega)
            (Nat.mod_lt _ c.len_pos) <| by
              have hc' : (ir.val : ZMod c.len) = -1 - ((i.val + 2 : ℕ) : ZMod c.len) := by
                simpa only [ir, idx, natCast_mod_eq] using
                  natCast_sub_one_sub (Nat.mod_lt _ c.len_pos)
              rw [natCast_sub_one_sub (Nat.mod_lt _ c.len_pos), natCast_mod_eq, Nat.cast_add,
                hc', natCast_mod_eq, Nat.cast_add, Nat.cast_add, Nat.cast_sub hr]; ring
        refine hadv_dir k c.reverse (circuit_reverse_isKCircuit hcirc)
          (fun j ↦ (hrev_pair j 1).symm ▸ hstep1 c hcC _)
          (fun j ↦ (hrev_pair j 2).symm ▸ hstep2 c hcC _) ir
          (hdk ▸ congrArg c.vert (Fin.ext <| by
            simpa [Nat.mod_eq_of_lt (show ir.val < c.len from ir.isLt)] using hir_val 0 (by omega)))
          (hdn ▸ congrArg c.vert (Fin.ext (hir_val 1 (by omega))))
          (hv ▸ congrArg c.vert
            (Fin.ext ((hir_val 2 (by omega)).trans (by simp [Nat.mod_eq_of_lt i.isLt]))))
      · exact hadv_dir k c hcirc (hstep1 c hcC) (hstep2 c hcC) i hdk.symm hdn hv.symm
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (K.vertexLink v).vertices.ncard, lam s(v, d k₀) = 0 := by
      obtain ⟨h01, hv0, hv1, hmem0⟩ := oneSkeleton_vertexLink_adj_iff.mp
        ((hd.2.2 ⟨0, hm0⟩ _).mpr ((cycAdj_iff_eq_next_or_prev hm0 ⟨0, hm0⟩ _).mpr (Or.inl rfl)))
      obtain ⟨c, ⟨hcC, i, hi⟩, _⟩ := hCuniq _ hmem0 (card_triple hv0 h01 hv1)
      obtain ⟨r, _, hr⟩ := (c.mem_window_iff 2 i v).mp (hi ▸ by simp); let p := c.step i r
      obtain ⟨k₀, hk₀⟩ := link_mem_range hd (show K.oneSkeleton.Adj v (c.vert (c.step p 2)) by
        rw [← hr]; exact edge_adj_of_tri (by simpa using c2_ne (hCcirc c hcC) p 0 2)
          (by rw [tri_swap23, ← window2_eq_triple]; exact (hCcirc c hcC).window_mem p))
      exact ⟨k₀, by rw [hk₀, ← hr]; exact hstep2 c hcC p⟩
    have hind (q : ℕ) : lam s(v, d ((cycNext hm0)^[3 * q] k₀)) = 0 ∧
        lam s(v, d ((cycNext hm0)^[3 * q + 1] k₀)) = 1 ∧
        lam s(v, d ((cycNext hm0)^[3 * q + 2] k₀)) = 1 := by
      induction q with
      | zero => obtain ⟨h1, h2, _⟩ := hadv k₀ hk₀; exact ⟨hk₀, h1, h2⟩
      | succ q ih =>
        obtain ⟨_, _, h3'⟩ := hadv _ ih.1
        rw [← show (cycNext hm0)^[3 * (q + 1)] k₀ =
            cycNext hm0 (cycNext hm0 (cycNext hm0 ((cycNext hm0)^[3 * q] k₀))) by
          simp only [show 3 * (q + 1) = 3 * q + 3 by omega, Function.iterate_succ_apply']] at h3'
        obtain ⟨h1, h2, _⟩ := hadv _ h3'
        exact ⟨h3', by simpa only [Function.iterate_succ_apply'] using h1,
          by simpa only [Function.iterate_succ_apply'] using h2⟩
    refine ⟨_, hm, d, hd, ⟨k₀.val % 3, Nat.mod_lt _ (by omega)⟩, fun j ↦ ?_⟩
    let m := (K.vertexLink v).vertices.ncard; let t := (j.val + m - k₀.val) % m
    have hj_eq : (cycNext hm0)^[t] k₀ = j := Fin.ext <| by
      rw [cycNext_iterate_val, add_comm]
      simpa [t, m, Nat.mod_eq_of_lt k₀.isLt] using mod_inv_add (b := k₀.val) hm0 j.isLt
    have ht_mod3 : t % 3 = (j.val + 3 - k₀.val % 3) % 3 := by
      obtain ⟨q₀, hq₀⟩ := h3
      rw [show t % 3 = (j.val + m - k₀.val) % 3 by
        simpa only [t, m, hq₀] using Nat.mod_mul_right_mod (j.val + m - k₀.val) 3 q₀]
      have := k₀.isLt; omega
    have := Nat.div_add_mod t 3; have hne10 : (1 : ZMod 3) ≠ 0 := by decide
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with hr0 | hr1 | hr2
    · have h0 := (hind (t / 3)).1; rw [show 3 * (t / 3) = t by omega, hj_eq] at h0
      simp only [h0, true_iff]; omega
    · have h1 := (hind (t / 3)).2.1; rw [show 3 * (t / 3) + 1 = t by omega, hj_eq] at h1
      simp only [h1, hne10, false_iff]; omega
    · have h1 := (hind (t / 3)).2.2; rw [show 3 * (t / 3) + 2 = t by omega, hj_eq] at h1
      simp only [h1, hne10, false_iff]; omega
  · rintro ⟨lam, hlam⟩
    let ex (τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3}) :=
      existsUnique_twoCircuit_of_isWeakSurfaceLabeling hK hdiv hlam τ.2.1 τ.2.2
    let circOf τ := (ex τ).choose; let s := Setoid.ker (fun τ ↦ Set.range ((circOf τ).window 2))
    refine ⟨Set.range (fun q : Quotient s ↦ circOf q.out), isKCircuitDecomposition_iff.mpr
      ⟨dim_ge_two_of_closedSurface hK, fun _ ⟨q, hq⟩ ↦ hq ▸ (ex q.out).choose_spec.1,
        fun σ hσ hc ↦ ?_⟩⟩
    let τ : {σ : Finset ι // σ ∈ K ∧ σ.card = 3} := ⟨σ, hσ, hc⟩; let q := Quotient.mk s τ
    have hqeq : Set.range ((circOf q.out).window 2) = Set.range ((circOf τ).window 2) :=
      Quotient.exact (Quotient.out_eq q)
    refine ⟨circOf q.out, ⟨⟨q, rfl⟩, hqeq.symm ▸ (ex τ).choose_spec.2.1⟩, ?_⟩
    rintro _ ⟨⟨q', rfl⟩, hσc'⟩
    exact congrArg (fun x : Quotient s ↦ circOf x.out) (by
      rw [← Quotient.out_eq q']
      exact Quotient.sound (((ex τ).choose_spec.2.2.2 _ (ex q'.out).choose_spec.1 hσc'
        (ex q'.out).choose_spec.2.2.1).range_window_eq 2))
end CircuitsAndDecompositions
end Papers.arxiv_2609_02701
