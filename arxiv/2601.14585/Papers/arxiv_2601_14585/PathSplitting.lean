module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.LinkableCount

/-!
# Cycle Periods, Directed Path Splitting, and Four-Region Cyclic Quad Geometry

Path splitting along `S.next` for stars and four-region cyclic quadruple geometry used in star
subdivisions and diagonal flips for Section 2 of Tomoki Nakamigawa,
*Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon.IsStar.next_iterate_card`, `CyclicPolygon.pathLen`, `CyclicPolygon.pathEdges`,
  `CyclicPolygon.pathInt`:
  canonical cycle period and directed path/interior decompositions on stars.
- `CyclicPolygon.CyclicQuad`, `CyclicPolygon.path_alternating_aux`:
  strict cyclic quadruples on `Circle` and alternating region propagation along directed star paths.

## Source correspondence

- Supports `scr2512.tex` (`arXiv:2601.14585`, Section 2):
  vertex traversal decomposition into directed paths $P_i$ and $Q_i$ and four-region partition
  $R_1, R_2, R_3, R_4$.

## Formalization notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section PathSplitting

private lemma next_iterate_mem' (S : CyclicPolygon) {v : Circle} (hv : v ∈ S.vertices) (m : ℕ) :
    S.next^[m] v ∈ S.vertices := by
  induction m with
  | zero => exact hv
  | succ k ih => rw [Function.iterate_succ_apply']; exact S.next_mem ih

private lemma next_iterate_injOn_of_period (S : CyclicPolygon) {a : Circle} (ha : a ∈ S.vertices)
    {p : ℕ} (hmin : ∀ m : ℕ, 0 < m → m < p → S.next^[m] a ≠ a) :
    Set.InjOn (fun i : ℕ ↦ S.next^[i] a) (Finset.range p) := by
  suffices hle : ∀ i j : ℕ, i < p → j < p → i ≤ j → S.next^[i] a = S.next^[j] a → i = j by
    intro i hi j hj heq
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases le_total i j with hij | hji
    · exact hle i j hi hj hij heq
    · exact (hle j i hj hi hji heq.symm).symm
  intro i j hi hj hij heq
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · exfalso
    have heq' : S.next^[i] a = S.next^[i] (S.next^[j - i] a) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq
    have hinj : Function.Injective (fun x : {y : Circle // y ∈ S.vertices} ↦
        (⟨S.next x.1, S.next_mem x.2⟩ : S.vertices)) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact Subtype.ext (S.next_injOn hx hy (Subtype.ext_iff.mp hxy))
    have hit : ∀ (m : ℕ) (x : S.vertices),
        ((fun z : S.vertices ↦ (⟨S.next z.1, S.next_mem z.2⟩ : S.vertices))^[m] x).1 =
          S.next^[m] x.1 := by
      intro m x
      induction m with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hsub : (⟨a, ha⟩ : S.vertices) = ⟨S.next^[j - i] a, next_iterate_mem' S ha (j - i)⟩ := by
      apply hinj.iterate i
      apply Subtype.ext
      rw [hit, hit]
      exact heq'
    exact hmin (j - i) (by omega) (by omega) (Subtype.ext_iff.mp hsub).symm

/-- On any star `S`, `S.next` visits all `S.vertices.card` vertices in a single full cycle from
any base vertex `a ∈ S.vertices`. -/
theorem IsStar.next_iterate_card {S : CyclicPolygon} (hS : S.IsStar) {a : Circle}
    (ha : a ∈ S.vertices) :
    S.next^[S.vertices.card] a = a ∧
      ∀ m : ℕ, 0 < m → m < S.vertices.card → S.next^[m] a ≠ a := by
  classical
  obtain ⟨k, hk⟩ := hS
  have hex_per : ∃ m : ℕ, 0 < m ∧ S.next^[m] a = a := by
    have hinj : ¬ Function.Injective (fun m : ℕ ↦
        (⟨S.next^[m] a, next_iterate_mem' S ha m⟩ : S.vertices)) :=
      not_injective_infinite_finite _
    simp only [Function.Injective, not_forall, Subtype.ext_iff] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hdiff : S.next^[j - i] (S.next^[i] a) = S.next^[i] a := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hij]
    have hinj_sub : Function.Injective (fun x : S.vertices ↦
        (⟨S.next x.1, S.next_mem x.2⟩ : S.vertices)) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact Subtype.ext (S.next_injOn hx hy (Subtype.ext_iff.mp hxy))
    have hit : ∀ (m : ℕ) (x : S.vertices),
        ((fun z : S.vertices ↦ (⟨S.next z.1, S.next_mem z.2⟩ : S.vertices))^[m] x).1 =
          S.next^[m] x.1 := by
      intro m x
      induction m with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have heq : (⟨S.next^[j - i] a, next_iterate_mem' S ha (j - i)⟩ : S.vertices) = ⟨a, ha⟩ := by
      apply hinj_sub.iterate i
      apply Subtype.ext
      rw [hit, hit, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hdiff]
    exact ⟨j - i, Nat.sub_pos_of_lt hlt, Subtype.ext_iff.mp heq⟩
  let p := Nat.find hex_per
  have hp : 0 < p ∧ S.next^[p] a = a := Nat.find_spec hex_per
  have hmin : ∀ m : ℕ, 0 < m → m < p → S.next^[m] a ≠ a := fun m hm0 hmp heq ↦
    Nat.find_min hex_per hmp ⟨hm0, heq⟩
  have hmod : ∀ m : ℕ, S.next^[m] a = S.next^[m % p] a := by
    intro m
    have hdiv := Nat.div_add_mod m p
    have hmult : ∀ q : ℕ, S.next^[p * q + m % p] a = S.next^[m % p] a := by
      intro q
      induction q with
      | zero => simp
      | succ t ih =>
        rw [show p * (t + 1) + m % p = (p * t + m % p) + p by ring,
          Function.iterate_add_apply, hp.2, ih]
    conv_lhs => rw [← hdiv]
    exact hmult (m / p)
  have himg : (Finset.range p).image (fun i ↦ S.next^[i] a) = S.vertices := by
    ext y
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact next_iterate_mem' S ha i
    · intro hy
      obtain ⟨m, hm⟩ := hk.transitive_next ha hy
      refine ⟨m % p, Nat.mod_lt m hp.1, ?_⟩
      rw [← hmod m, hm]
  have hcard : p = S.vertices.card := by
    rw [← himg, Finset.card_image_of_injOn (next_iterate_injOn_of_period S ha hmin),
      Finset.card_range]
  rw [← hcard]
  exact ⟨hp.2, hmin⟩

/-- The minimal positive iterate index `k` such that `S.next^[k] a = b` on a star `S`. -/
noncomputable def pathLen (S : CyclicPolygon) (a b : Circle) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, S.next^[n] a = b then Nat.find h else 0

lemma pathLen_spec {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    0 < pathLen S a b ∧ pathLen S a b < S.vertices.card ∧
      S.next^[pathLen S a b] a = b ∧
      ∀ m : ℕ, m < pathLen S a b → S.next^[m] a ≠ b := by
  classical
  obtain ⟨k, hk⟩ := hS
  have hex := hk.transitive_next ha hb
  have hdef : pathLen S a b = Nat.find hex := by
    dsimp only [pathLen]; split_ifs; rfl
  rw [hdef]
  have hfind := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < Nat.find hex → S.next^[m] a ≠ b :=
    fun m hm ↦ Nat.find_min hex hm
  have hpos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0] at hfind; exact (hab hfind).elim
    · exact hpos
  have hlt : Nat.find hex < S.vertices.card := by
    by_contra hge
    have hle : S.vertices.card ≤ Nat.find hex := not_lt.mp hge
    have hper := (IsStar.next_iterate_card ⟨k, hk⟩ ha).1
    have hred : S.next^[Nat.find hex - S.vertices.card] a = b := by
      have h1 : S.next^[Nat.find hex] a =
          S.next^[Nat.find hex - S.vertices.card] (S.next^[S.vertices.card] a) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
      rw [hper] at h1
      exact h1.symm.trans hfind
    have hcpos : 0 < S.vertices.card := lt_of_lt_of_le (by omega) S.three_le_card_vertices
    exact hmin (Nat.find hex - S.vertices.card) (by omega) hred
  exact ⟨hpos, hlt, hfind, hmin⟩

lemma pathLen_add_symm {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    pathLen S a b + pathLen S b a = S.vertices.card := by
  have h1 := pathLen_spec hS ha hb hab
  have h2 := pathLen_spec hS hb ha hab.symm
  have hper := IsStar.next_iterate_card hS ha
  have hback : S.next^[S.vertices.card - pathLen S a b] b = a := by
    calc
      S.next^[S.vertices.card - pathLen S a b] b
          = S.next^[S.vertices.card - pathLen S a b] (S.next^[pathLen S a b] a) := by
            rw [h1.2.2.1]
      _ = S.next^[S.vertices.card] a := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1.2.1.le]
      _ = a := hper.1
  have hle1 : pathLen S b a ≤ S.vertices.card - pathLen S a b := by
    by_contra hgt
    exact h2.2.2.2 (S.vertices.card - pathLen S a b) (not_le.mp hgt) hback
  have hloop : S.next^[pathLen S b a + pathLen S a b] a = a := by
    rw [Function.iterate_add_apply, h1.2.2.1, h2.2.2.1]
  have hge : S.vertices.card ≤ pathLen S a b + pathLen S b a := by
    by_contra hlt
    exact hper.2 (pathLen S b a + pathLen S a b) (by omega) (by omega) hloop
  have := h1.2.1
  omega

/-- The directed edge segment along `S` from `a` to `b`. -/
noncomputable def pathEdges (S : CyclicPolygon) (a b : Circle) : Finset (Circle × Circle) := by
  classical
  exact (Finset.range (pathLen S a b)).image fun i ↦ (S.next^[i] a, S.next^[i + 1] a)

/-- The internal vertices strictly between `a` and `b` along `S`. -/
noncomputable def pathInt (S : CyclicPolygon) (a b : Circle) : Finset Circle := by
  classical
  exact (Finset.Ioo 0 (pathLen S a b)).image fun i ↦ S.next^[i] a

lemma mem_pathEdges_iff {S : CyclicPolygon} {a b : Circle} {e : Circle × Circle} :
    e ∈ pathEdges S a b ↔
      ∃ i < pathLen S a b, e = (S.next^[i] a, S.next^[i + 1] a) := by
  classical
  change e ∈ (Finset.range (pathLen S a b)).image (fun i ↦ (S.next^[i] a, S.next^[i + 1] a)) ↔ _
  simp [eq_comm]

lemma mem_pathInt_iff {S : CyclicPolygon} {a b v : Circle} :
    v ∈ pathInt S a b ↔
      ∃ i : ℕ, 0 < i ∧ i < pathLen S a b ∧ S.next^[i] a = v := by
  classical
  change v ∈ (Finset.Ioo 0 (pathLen S a b)).image (fun i ↦ S.next^[i] a) ↔ _
  simp only [Finset.mem_image, Finset.mem_Ioo]
  constructor
  · rintro ⟨i, ⟨hi0, hil⟩, hi⟩; exact ⟨i, hi0, hil, hi⟩
  · rintro ⟨i, hi0, hil, hi⟩; exact ⟨i, ⟨hi0, hil⟩, hi⟩

lemma pathEdges_subset {S : CyclicPolygon} {a b : Circle} (ha : a ∈ S.vertices) :
    pathEdges S a b ⊆ S.edges := by
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_pathEdges_iff.mp he
  rw [Function.iterate_succ_apply']
  exact S.next_edge_mem (next_iterate_mem' S ha i)

lemma pathInt_subset {S : CyclicPolygon} {a b : Circle} (ha : a ∈ S.vertices) :
    pathInt S a b ⊆ S.vertices := by
  intro v hv
  obtain ⟨i, _, _, rfl⟩ := mem_pathInt_iff.mp hv
  exact next_iterate_mem' S ha i

lemma pathEdges_eq_singleton_of_edge {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (hab : (a, b) ∈ S.edges) : pathEdges S a b = {(a, b)} := by
  have ha : a ∈ S.vertices := (S.edges_subset _ hab).1
  have hb : b ∈ S.vertices := (S.edges_subset _ hab).2
  have hne : a ≠ b := S.ne_of_edge_mem hab
  have hlen1 : pathLen S a b = 1 := by
    have hs := pathLen_spec hS ha hb hne
    have hle : pathLen S a b ≤ 1 := by
      by_contra hgt
      exact hs.2.2.2 1 (by omega) (eq_next_of_edge_mem hab).symm
    omega
  ext e
  simp only [mem_pathEdges_iff, hlen1, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Function.iterate_zero, id_eq]
    exact Prod.ext rfl (eq_next_of_edge_mem hab).symm
  · rintro rfl
    refine ⟨0, by omega, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    exact Prod.ext rfl (eq_next_of_edge_mem hab)

lemma mem_pathEdges_or_symm {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) {e : Circle × Circle} :
    e ∈ pathEdges S a b ∨ e ∈ pathEdges S b a ↔ e ∈ S.edges := by
  classical
  constructor
  · rintro (h | h)
    · exact pathEdges_subset ha h
    · exact pathEdges_subset hb h
  · intro he
    have he1 : e.1 ∈ S.vertices := (S.edges_subset _ he).1
    have hper := (IsStar.next_iterate_card hS ha).1
    obtain ⟨k, hk⟩ := hS
    have himg : (Finset.range S.vertices.card).image (fun i ↦ S.next^[i] a) = S.vertices := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩; exact next_iterate_mem' S ha i
      · intro hy
        obtain ⟨m, hm⟩ := hk.transitive_next ha hy
        have hcpos : 0 < S.vertices.card := lt_of_lt_of_le (by omega) S.three_le_card_vertices
        have hmod : S.next^[m] a = S.next^[m % S.vertices.card] a := by
          have hdiv := Nat.div_add_mod m S.vertices.card
          have hmult : ∀ q : ℕ,
              S.next^[S.vertices.card * q + m % S.vertices.card] a =
                S.next^[m % S.vertices.card] a := by
            intro q
            induction q with
            | zero => simp
            | succ t ih =>
              rw [show S.vertices.card * (t + 1) + m % S.vertices.card =
                  (S.vertices.card * t + m % S.vertices.card) + S.vertices.card by ring,
                Function.iterate_add_apply, hper, ih]
          conv_lhs => rw [← hdiv]
          exact hmult (m / S.vertices.card)
        exact ⟨m % S.vertices.card, Nat.mod_lt m hcpos, hmod.symm.trans hm⟩
    have he1' : e.1 ∈ (Finset.range S.vertices.card).image (fun i ↦ S.next^[i] a) := by
      rw [himg]; exact he1
    obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp he1'
    rw [Finset.mem_range] at hi_rng
    have hep : e = (S.next^[i] a, S.next^[i + 1] a) := by
      rw [Function.iterate_succ_apply', hi_eq]
      exact Prod.ext rfl (eq_next_of_edge_mem he)
    by_cases hi_lt : i < pathLen S a b
    · exact Or.inl (mem_pathEdges_iff.mpr ⟨i, hi_lt, hep⟩)
    · have hS' : S.IsStar := ⟨k, hk⟩
      have hspec := pathLen_spec hS' ha hb hab
      have hadd := pathLen_add_symm hS' ha hb hab
      have hle : pathLen S a b ≤ i := not_lt.mp hi_lt
      refine Or.inr (mem_pathEdges_iff.mpr ⟨i - pathLen S a b, by omega, ?_⟩)
      rw [hep]
      congr 1
      · calc
          S.next^[i] a = S.next^[i - pathLen S a b + pathLen S a b] a := by
            rw [Nat.sub_add_cancel hle]
          _ = S.next^[i - pathLen S a b] (S.next^[pathLen S a b] a) :=
            Function.iterate_add_apply S.next (i - pathLen S a b) (pathLen S a b) a
          _ = S.next^[i - pathLen S a b] b := by rw [hspec.2.2.1]
      · calc
          S.next^[i + 1] a = S.next^[i - pathLen S a b + 1 + pathLen S a b] a := by
            rw [show i - pathLen S a b + 1 + pathLen S a b = i + 1 by omega]
          _ = S.next^[i - pathLen S a b + 1] (S.next^[pathLen S a b] a) :=
            Function.iterate_add_apply S.next (i - pathLen S a b + 1) (pathLen S a b) a
          _ = S.next^[i - pathLen S a b + 1] b := by rw [hspec.2.2.1]

lemma pathEdges_disjoint_symm {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    Disjoint (pathEdges S a b) (pathEdges S b a) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he1
  obtain ⟨j, hj, heq⟩ := mem_pathEdges_iff.mp he2
  have h1 : S.next^[i] a = S.next^[j] b := (Prod.ext_iff.mp heq).1
  have hspec := pathLen_spec hS ha hb hab
  have hadd := pathLen_add_symm hS ha hb hab
  have hper := IsStar.next_iterate_card hS ha
  have hj_eq : S.next^[j + pathLen S a b] a = S.next^[i] a := by
    rw [Function.iterate_add_apply, hspec.2.2.1, h1]
  have hinj := next_iterate_injOn_of_period S ha hper.2
  have hi_mem : i ∈ (Finset.range S.vertices.card : Set ℕ) := by
    rw [Finset.coe_range, Set.mem_Iio]; omega
  have hj_mem : j + pathLen S a b ∈ (Finset.range S.vertices.card : Set ℕ) := by
    rw [Finset.coe_range, Set.mem_Iio]; omega
  have heq_idx := hinj hj_mem hi_mem hj_eq
  omega

lemma pathInt_disjoint_symm {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    Disjoint (pathInt S a b) (pathInt S b a) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hv1
  obtain ⟨j, hj0, hjl, hj⟩ := mem_pathInt_iff.mp hv2
  have hspec := pathLen_spec hS ha hb hab
  have hadd := pathLen_add_symm hS ha hb hab
  have hper := IsStar.next_iterate_card hS ha
  have hj_eq : S.next^[j + pathLen S a b] a = S.next^[i] a := by
    rw [Function.iterate_add_apply, hspec.2.2.1, hj]
  have hinj := next_iterate_injOn_of_period S ha hper.2
  have hi_mem : i ∈ (Finset.range S.vertices.card : Set ℕ) := by
    rw [Finset.coe_range, Set.mem_Iio]; omega
  have hj_mem : j + pathLen S a b ∈ (Finset.range S.vertices.card : Set ℕ) := by
    rw [Finset.coe_range, Set.mem_Iio]; omega
  have heq_idx := hinj hj_mem hi_mem hj_eq
  omega

lemma notMem_pathInt_endpoints {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    a ∉ pathInt S a b ∧ b ∉ pathInt S a b := by
  have hspec := pathLen_spec hS ha hb hab
  have hper := IsStar.next_iterate_card hS ha
  refine ⟨?_, ?_⟩
  · intro ha_in
    obtain ⟨i, hi0, hil, hi⟩ := mem_pathInt_iff.mp ha_in
    exact hper.2 i hi0 (hil.trans hspec.2.1) hi
  · intro hb_in
    obtain ⟨i, hi0, hil, hi⟩ := mem_pathInt_iff.mp hb_in
    exact hspec.2.2.2 i hil hi

lemma mem_pathInt_or_symm {S : CyclicPolygon} (hS : S.IsStar) {a b v : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    v = a ∨ v = b ∨ v ∈ pathInt S a b ∨ v ∈ pathInt S b a ↔ v ∈ S.vertices := by
  classical
  constructor
  · rintro (rfl | rfl | hv1 | hv2)
    · exact ha
    · exact hb
    · exact pathInt_subset ha hv1
    · exact pathInt_subset hb hv2
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    by_cases hvb : v = b
    · exact Or.inr (Or.inl hvb)
    right; right
    have hper := IsStar.next_iterate_card hS ha
    have hspec := pathLen_spec hS ha hb hab
    have hadd := pathLen_add_symm hS ha hb hab
    obtain ⟨k, hk⟩ := hS
    have himg : (Finset.range S.vertices.card).image (fun i ↦ S.next^[i] a) = S.vertices := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, _, rfl⟩; exact next_iterate_mem' S ha i
      · intro hy
        obtain ⟨m, hm⟩ := hk.transitive_next ha hy
        have hcpos : 0 < S.vertices.card := lt_of_lt_of_le (by omega) S.three_le_card_vertices
        have hmod : S.next^[m] a = S.next^[m % S.vertices.card] a := by
          have hdiv := Nat.div_add_mod m S.vertices.card
          have hmult : ∀ q : ℕ,
              S.next^[S.vertices.card * q + m % S.vertices.card] a =
                S.next^[m % S.vertices.card] a := by
            intro q
            induction q with
            | zero => simp
            | succ t ih =>
              rw [show S.vertices.card * (t + 1) + m % S.vertices.card =
                  (S.vertices.card * t + m % S.vertices.card) + S.vertices.card by ring,
                Function.iterate_add_apply, hper.1, ih]
          conv_lhs => rw [← hdiv]
          exact hmult (m / S.vertices.card)
        exact ⟨m % S.vertices.card, Nat.mod_lt m hcpos, hmod.symm.trans hm⟩
    have hv' : v ∈ (Finset.range S.vertices.card).image (fun i ↦ S.next^[i] a) := by
      rw [himg]; exact hv
    obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hv'
    rw [Finset.mem_range] at hi_rng
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact (hva hi_eq.symm).elim
      · exact hpos
    rcases lt_trichotomy i (pathLen S a b) with hlt | heq | hgt
    · exact Or.inl (mem_pathInt_iff.mpr ⟨i, hi0, hlt, hi_eq⟩)
    · exfalso; apply hvb; rw [← hi_eq, heq, hspec.2.2.1]
    · right
      refine mem_pathInt_iff.mpr ⟨i - pathLen S a b, by omega, by omega, ?_⟩
      calc
        S.next^[i - pathLen S a b] b
            = S.next^[i - pathLen S a b] (S.next^[pathLen S a b] a) := by rw [hspec.2.2.1]
        _ = S.next^[i - pathLen S a b + pathLen S a b] a :=
            (Function.iterate_add_apply S.next (i - pathLen S a b) (pathLen S a b) a).symm
        _ = v := by rw [Nat.sub_add_cancel hgt.le, hi_eq]

lemma mem_pathEdges_iff_mem_pathInt {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) {e : Circle × Circle}
    (he : e ∈ S.edges) :
    e ∈ pathEdges S a b ↔
      (e.1 = a ∨ e.1 ∈ pathInt S a b) ∧ (e.2 = b ∨ e.2 ∈ pathInt S a b) := by
  have hspec := pathLen_spec hS ha hb hab
  have hnot := notMem_pathInt_endpoints hS ha hb hab
  have hnot' := notMem_pathInt_endpoints hS hb ha hab.symm
  have hdisj := pathInt_disjoint_symm hS ha hb hab
  constructor
  · intro he_pe
    obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he_pe
    dsimp only
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact Or.inl rfl
      · exact Or.inr (mem_pathInt_iff.mpr ⟨i, hi0, hi, rfl⟩)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
      · left; rw [show i + 1 = pathLen S a b from hi1, hspec.2.2.1]
      · exact Or.inr (mem_pathInt_iff.mpr ⟨i + 1, by omega, hi1, rfl⟩)
  · rintro ⟨h1, h2⟩
    rcases (mem_pathEdges_or_symm hS ha hb hab).mpr he with he_ab | he_ba
    · exact he_ab
    · exfalso
      obtain ⟨j, hj, rfl⟩ := mem_pathEdges_iff.mp he_ba
      dsimp only at h1 h2
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Function.iterate_zero, id_eq] at h1
        rcases h1 with hba | hb_in
        · exact hab hba.symm
        · exact hnot.2 hb_in
      · have hj_in : S.next^[j] b ∈ pathInt S b a := mem_pathInt_iff.mpr ⟨j, hj0, hj, rfl⟩
        rcases h1 with hja | hja
        · exact hnot'.2 (hja ▸ hj_in)
        · exact Finset.disjoint_left.mp hdisj hja hj_in

lemma mem_edgeVertices_pathEdges_iff {S : CyclicPolygon} (hS : S.IsStar) {a b v : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    v ∈ edgeVertices (pathEdges S a b) ↔ v = a ∨ v ∈ pathInt S a b := by
  rw [mem_edgeVertices_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hw_S := pathEdges_subset ha hw
    exact ((mem_pathEdges_iff_mem_pathInt hS ha hb hab hw_S).mp hw).1
  · rintro (hva | hv)
    · rw [hva]
      refine ⟨S.next a, mem_pathEdges_iff.mpr ⟨0, (pathLen_spec hS ha hb hab).1, ?_⟩⟩
      simp
    · obtain ⟨i, _, hi, rfl⟩ := mem_pathInt_iff.mp hv
      exact ⟨S.next^[i + 1] a, mem_pathEdges_iff.mpr ⟨i, hi, rfl⟩⟩

lemma pathEdges_split_of_mem_pathInt {S : CyclicPolygon} (hS : S.IsStar) {a b x : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) (hx : x ∈ pathInt S a b) :
    pathLen S a b = pathLen S a x + pathLen S x b ∧
      (∀ e : Circle × Circle, e ∈ pathEdges S a b ↔ e ∈ pathEdges S a x ∨ e ∈ pathEdges S x b) ∧
      Disjoint (pathEdges S a x) (pathEdges S x b) ∧
      (∀ v : Circle, v ∈ pathInt S a b ↔ v = x ∨ v ∈ pathInt S a x ∨ v ∈ pathInt S x b) := by
  obtain ⟨k, hk0, hkl, rfl⟩ := mem_pathInt_iff.mp hx
  set x := S.next^[k] a
  have hxV : x ∈ S.vertices := next_iterate_mem' S ha k
  have hspec_ab := pathLen_spec hS ha hb hab
  have hper := IsStar.next_iterate_card hS ha
  have hax : a ≠ x := fun h ↦ hper.2 k hk0 (hkl.trans hspec_ab.2.1) h.symm
  have hxb : x ≠ b := fun h ↦ hspec_ab.2.2.2 k hkl h
  have hspec_ax := pathLen_spec hS ha hxV hax
  have hspec_xb := pathLen_spec hS hxV hb hxb
  have hlen_ax : pathLen S a x = k := by
    apply le_antisymm
    · by_contra hgt; exact hspec_ax.2.2.2 k (not_le.mp hgt) rfl
    · by_contra hlt
      have heq : S.next^[pathLen S a x] a = S.next^[k] a := hspec_ax.2.2.1
      have hinj := next_iterate_injOn_of_period S ha hper.2
      have := hinj (by rw [Finset.coe_range, Set.mem_Iio]; omega)
        (by rw [Finset.coe_range, Set.mem_Iio]; omega) heq
      omega
  have hlen_xb : pathLen S x b = pathLen S a b - k := by
    have h1 : S.next^[pathLen S a b - k] x = b := by
      dsimp only [x]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkl.le, hspec_ab.2.2.1]
    have hle : pathLen S x b ≤ pathLen S a b - k := by
      by_contra hgt; exact hspec_xb.2.2.2 (pathLen S a b - k) (not_le.mp hgt) h1
    have hge : pathLen S a b - k ≤ pathLen S x b := by
      by_contra hlt
      have h2 : S.next^[pathLen S x b + k] a = b := by
        rw [Function.iterate_add_apply]; exact hspec_xb.2.2.1
      exact hspec_ab.2.2.2 (pathLen S x b + k) (by omega) h2
    omega
  have hsum : pathLen S a b = pathLen S a x + pathLen S x b := by omega
  have hun : ∀ e : Circle × Circle,
      e ∈ pathEdges S a b ↔ e ∈ pathEdges S a x ∨ e ∈ pathEdges S x b := by
    intro e
    simp only [mem_pathEdges_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hix : i < k
      · exact Or.inl ⟨i, by omega, rfl⟩
      · right
        refine ⟨i - k, by omega, ?_⟩
        dsimp only [x]
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show i - k + k = i by omega, show i - k + 1 + k = i + 1 by omega]
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · refine ⟨j + k, by omega, ?_⟩
        dsimp only [x]
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show j + 1 + k = j + k + 1 by omega]
  have hdisj : Disjoint (pathEdges S a x) (pathEdges S x b) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he1
    obtain ⟨j, hj, heq⟩ := mem_pathEdges_iff.mp he2
    have h1 : S.next^[i] a = S.next^[j] x := (Prod.ext_iff.mp heq).1
    have hj_eq : S.next^[j + k] a = S.next^[i] a := by
      dsimp only [x] at h1; rw [Function.iterate_add_apply]; exact h1.symm
    have hinj := next_iterate_injOn_of_period S ha hper.2
    have := hinj (by rw [Finset.coe_range, Set.mem_Iio]; omega)
      (by rw [Finset.coe_range, Set.mem_Iio]; omega) hj_eq
    omega
  have hint : ∀ v : Circle,
      v ∈ pathInt S a b ↔ v = x ∨ v ∈ pathInt S a x ∨ v ∈ pathInt S x b := by
    intro v
    simp only [mem_pathInt_iff]
    constructor
    · rintro ⟨i, hi0, hil, rfl⟩
      rcases lt_trichotomy i k with hik | rfl | hki
      · exact Or.inr (Or.inl ⟨i, hi0, by omega, rfl⟩)
      · exact Or.inl rfl
      · right; right
        refine ⟨i - k, by omega, by omega, ?_⟩
        dsimp only [x]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hki.le]
    · rintro (rfl | ⟨i, hi0, hil, rfl⟩ | ⟨j, hj0, hjl, rfl⟩)
      · exact ⟨k, hk0, hkl, rfl⟩
      · exact ⟨i, hi0, by omega, rfl⟩
      · refine ⟨j + k, by omega, by omega, ?_⟩
        dsimp only [x]; rw [Function.iterate_add_apply]
  exact ⟨hsum, hun, hdisj, hint⟩

lemma pathEdges_mem_of_mem_pathInt {S : CyclicPolygon} {a b y : Circle}
    (ha : a ∈ S.vertices) (hy : y ∈ pathInt S a b) :
    (S.prev y, y) ∈ pathEdges S a b ∧ (y, S.next y) ∈ pathEdges S a b := by
  obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hy
  constructor
  · refine mem_pathEdges_iff.mpr ⟨i - 1, by omega, ?_⟩
    have hi1 : (i - 1).succ = i := by omega
    have hp := S.prev_next (next_iterate_mem' S ha (i - 1))
    rw [← Function.iterate_succ_apply' S.next (i - 1) a, hi1] at hp
    rw [← Nat.succ_eq_add_one, hi1]
    exact Prod.ext hp rfl
  · exact mem_pathEdges_iff.mpr ⟨i, hil, by rw [Function.iterate_succ_apply']⟩

lemma prev_end_mem_pathEdges {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    (S.prev b, b) ∈ pathEdges S a b := by
  have hS_in := S.prev_edge_mem hb
  rw [mem_pathEdges_iff_mem_pathInt hS ha hb hab hS_in]
  refine ⟨?_, Or.inl rfl⟩
  by_cases hpa : S.prev b = a
  · exact Or.inl hpa
  · right
    have hspec := pathLen_spec hS ha hb hab
    refine mem_pathInt_iff.mpr ⟨pathLen S a b - 1, ?_, by omega, ?_⟩
    · by_contra h0
      have hlen1 : pathLen S a b = 1 := by omega
      have hnext : S.next a = b := by
        have := hspec.2.2.1; rw [hlen1, Function.iterate_one] at this; exact this
      exact hpa (by rw [← hnext, S.prev_next ha])
    · have h1 := hspec.2.2.1
      rw [← Nat.sub_add_cancel hspec.1,
        Function.iterate_succ_apply' S.next (pathLen S a b - 1)] at h1
      have hp := S.prev_next (next_iterate_mem' S ha (pathLen S a b - 1))
      rw [h1] at hp
      exact hp.symm

lemma next_start_mem_pathEdges {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b) :
    (a, S.next a) ∈ pathEdges S a b :=
  mem_pathEdges_iff.mpr ⟨0, (pathLen_spec hS ha hb hab).1, by simp⟩

end PathSplitting

section FourRegions

/-- Four points `(p₁, p₂, p₃, p₄)` arranged in strict anti-clockwise cyclic order on `Circle`. -/
structure CyclicQuad (p₁ p₂ p₃ p₄ : Circle) : Prop where
  /-- `p₁, p₂, p₃` form a strict counterclockwise triple. -/
  triple₁₂₃ : Circle.IsStrictCyclicTriple p₁ p₂ p₃
  /-- `p₁, p₃, p₄` form a strict counterclockwise triple. -/
  triple₁₃₄ : Circle.IsStrictCyclicTriple p₁ p₃ p₄

lemma cyclicQuad_of_separates {u₁ u₂ v₁ v₂ : Circle}
    (hsep : Circle.Separates u₁ u₂ v₁ v₂) (hv₁ : Circle.IsStrictCyclicTriple u₁ v₁ u₂) :
    CyclicQuad u₁ v₁ u₂ v₂ := by
  refine ⟨hv₁, ?_⟩
  rcases Circle.separates_iff.mp hsep with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2.rotate.rotate
  · exact (hv₁.asymm h2).elim

lemma CyclicQuad.rotate {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    CyclicQuad p₂ p₃ p₄ p₁ := by
  have h234 : Circle.IsStrictCyclicTriple p₂ p₃ p₄ :=
    (hq.triple₁₃₄.rotate.trans hq.triple₁₂₃.rotate.rotate).rotate.rotate
  have h241 : Circle.IsStrictCyclicTriple p₂ p₄ p₁ :=
    (hq.triple₁₂₃.trans hq.triple₁₃₄).rotate
  exact ⟨h234, h241⟩

lemma CyclicQuad.angleDiff_lt {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    0 < Circle.angleDiff p₁ p₂ ∧
      Circle.angleDiff p₁ p₂ < Circle.angleDiff p₁ p₃ ∧
      Circle.angleDiff p₁ p₃ < Circle.angleDiff p₁ p₄ ∧
      Circle.angleDiff p₁ p₄ < 2 * Real.pi := by
  have h123 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hq.triple₁₂₃
  have h134 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hq.triple₁₃₄
  exact ⟨h123.1, h123.2, h134.2, Circle.angleDiff_lt_two_pi p₁ p₄⟩

lemma CyclicQuad.triple₄₁₂ {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₄ p₁ p₂ :=
  hq.rotate.rotate.rotate.triple₁₂₃

lemma CyclicQuad.triple₁₂₄ {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₁ p₂ p₄ :=
  hq.triple₁₂₃.trans hq.triple₁₃₄

lemma CyclicQuad.triple₁_iff {p₁ p₂ p₃ p₄ z : Circle} (_ : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₁ z p₂ ↔
      0 < Circle.angleDiff p₁ z ∧ Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₂ :=
  Circle.isStrictCyclicTriple_iff_angleDiff_lt

lemma CyclicQuad.triple₂_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₂ z p₃ ↔
      Circle.angleDiff p₁ p₂ < Circle.angleDiff p₁ z ∧
        Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₃ :=
  Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hq.angleDiff_lt.2.1

lemma CyclicQuad.triple₃_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₃ z p₄ ↔
      Circle.angleDiff p₁ p₃ < Circle.angleDiff p₁ z ∧
        Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₄ :=
  Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hq.angleDiff_lt.2.2.1

lemma CyclicQuad.triple₄_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₄ z p₁ ↔ Circle.angleDiff p₁ p₄ < Circle.angleDiff p₁ z := by
  rw [Circle.isStrictCyclicTriple_iff_rotate, Circle.isStrictCyclicTriple_iff_rotate,
    Circle.isStrictCyclicTriple_iff_angleDiff_lt]
  have h14 : 0 < Circle.angleDiff p₁ p₄ := hq.angleDiff_lt.1.trans
    (hq.angleDiff_lt.2.1.trans hq.angleDiff_lt.2.2.1)
  exact and_iff_right h14

lemma CyclicQuad.triple₁₃_iff {p₁ p₂ p₃ p₄ z : Circle} (_ : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₁ z p₃ ↔
      0 < Circle.angleDiff p₁ z ∧ Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₃ :=
  Circle.isStrictCyclicTriple_iff_angleDiff_lt

lemma CyclicQuad.triple₃₁_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₃ z p₁ ↔ Circle.angleDiff p₁ p₃ < Circle.angleDiff p₁ z := by
  rw [Circle.isStrictCyclicTriple_iff_rotate, Circle.isStrictCyclicTriple_iff_rotate,
    Circle.isStrictCyclicTriple_iff_angleDiff_lt]
  have h13 : 0 < Circle.angleDiff p₁ p₃ := hq.angleDiff_lt.1.trans hq.angleDiff_lt.2.1
  exact and_iff_right h13

lemma CyclicQuad.triple₂₄_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₂ z p₄ ↔
      Circle.angleDiff p₁ p₂ < Circle.angleDiff p₁ z ∧
        Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₄ :=
  Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
    (hq.angleDiff_lt.2.1.trans hq.angleDiff_lt.2.2.1)

lemma CyclicQuad.triple₄₂_iff {p₁ p₂ p₃ p₄ z : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    Circle.IsStrictCyclicTriple p₄ z p₂ ↔
      Circle.angleDiff p₁ z < Circle.angleDiff p₁ p₂ ∨
        Circle.angleDiff p₁ p₄ < Circle.angleDiff p₁ z := by
  have ha := hq.angleDiff_lt
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot.1 with heq | hgt
    · have hzp : z = p₂ := by
        by_contra hne
        exact Circle.angleDiff_ne_of_ne hne heq.symm
      exact hz.ne_two_three hzp
    · rcases eq_or_lt_of_le hnot.2 with heq | hlt
      · have hzp : z = p₄ := by
          by_contra hne
          exact Circle.angleDiff_ne_of_ne hne heq
        exact hz.ne_one_two hzp.symm
      · exact hz.asymm (hq.triple₂₄_iff.mpr ⟨hgt, hlt⟩)
  · rintro (hlt | hgt)
    · by_cases hz1 : z = p₁
      · rw [hz1]; exact hq.triple₄₁₂
      · have hzpos : 0 < Circle.angleDiff p₁ z := Circle.angleDiff_pos (Ne.symm hz1)
        have hz12 : Circle.IsStrictCyclicTriple p₁ z p₂ :=
          Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hzpos, hlt⟩
        exact (hq.triple₄₁₂.rotate.rotate.trans hz12.rotate.rotate).rotate
    · have hp1z : Circle.IsStrictCyclicTriple p₄ z p₁ := hq.triple₄_iff.mpr hgt
      exact hp1z.trans hq.triple₄₁₂

lemma CyclicQuad.mem_openArc₃_of_mem_openArc₁ {p₁ p₂ p₃ p₄ x y : Circle}
    (hq : CyclicQuad p₁ p₂ p₃ p₄) (hx : Circle.IsStrictCyclicTriple p₁ x p₂)
    (hs13 : Circle.Separates p₁ p₃ x y) (hs24 : Circle.Separates p₂ p₄ x y) :
    Circle.IsStrictCyclicTriple p₃ y p₄ := by
  have ha := hq.angleDiff_lt
  have hx_lt := hq.triple₁_iff.mp hx
  have hy31 : Circle.IsStrictCyclicTriple p₃ y p₁ := by
    rcases Circle.separates_iff.mp hs13 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact ((hq.triple₁₃_iff.mpr ⟨hx_lt.1, hx_lt.2.trans ha.2.1⟩).asymm h).elim
  have hy24 : Circle.IsStrictCyclicTriple p₂ y p₄ := by
    rcases Circle.separates_iff.mp hs24 with ⟨h, _⟩ | ⟨h, _⟩
    · exact ((hq.triple₄₂_iff.mpr (Or.inl hx_lt.2)).asymm h).elim
    · exact h
  have hy3 := hq.triple₃₁_iff.mp hy31
  have hy24' := hq.triple₂₄_iff.mp hy24
  exact hq.triple₃_iff.mpr ⟨hy3, hy24'.2⟩

lemma CyclicQuad.mem_openArc₁_of_mem_openArc₃ {p₁ p₂ p₃ p₄ x y : Circle}
    (hq : CyclicQuad p₁ p₂ p₃ p₄) (hx : Circle.IsStrictCyclicTriple p₃ x p₄)
    (hs13 : Circle.Separates p₁ p₃ x y) (hs24 : Circle.Separates p₂ p₄ x y) :
    Circle.IsStrictCyclicTriple p₁ y p₂ :=
  hq.rotate.rotate.mem_openArc₃_of_mem_openArc₁ hx
    ((Circle.separates_swap_left _ _ _ _).mp hs13)
    ((Circle.separates_swap_left _ _ _ _).mp hs24)

lemma CyclicQuad.mem_openArc₄_of_mem_openArc₂ {p₁ p₂ p₃ p₄ x y : Circle}
    (hq : CyclicQuad p₁ p₂ p₃ p₄) (hx : Circle.IsStrictCyclicTriple p₂ x p₃)
    (hs13 : Circle.Separates p₁ p₃ x y) (hs24 : Circle.Separates p₂ p₄ x y) :
    Circle.IsStrictCyclicTriple p₄ y p₁ :=
  hq.rotate.mem_openArc₃_of_mem_openArc₁ hx hs24 ((Circle.separates_swap_left _ _ _ _).mp hs13)

lemma CyclicQuad.mem_openArc₂_of_mem_openArc₄ {p₁ p₂ p₃ p₄ x y : Circle}
    (hq : CyclicQuad p₁ p₂ p₃ p₄) (hx : Circle.IsStrictCyclicTriple p₄ x p₁)
    (hs13 : Circle.Separates p₁ p₃ x y) (hs24 : Circle.Separates p₂ p₄ x y) :
    Circle.IsStrictCyclicTriple p₂ y p₃ :=
  hq.rotate.rotate.rotate.mem_openArc₃_of_mem_openArc₁ hx
    ((Circle.separates_swap_left _ _ _ _).mp hs24) hs13

lemma CyclicQuad.disjoint_openArc_even_odd {p₁ p₂ p₃ p₄ x : Circle}
    (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    ¬ ((Circle.IsStrictCyclicTriple p₂ x p₃ ∨ Circle.IsStrictCyclicTriple p₄ x p₁) ∧
       (Circle.IsStrictCyclicTriple p₁ x p₂ ∨ Circle.IsStrictCyclicTriple p₃ x p₄)) := by
  have ha := hq.angleDiff_lt
  rintro ⟨h24, h13⟩
  rcases h24 with h2 | h4 <;> rcases h13 with h1 | h3
  · have := (hq.triple₂_iff.mp h2).1; have := (hq.triple₁_iff.mp h1).2; linarith
  · have := (hq.triple₂_iff.mp h2).2; have := (hq.triple₃_iff.mp h3).1; linarith
  · have := hq.triple₄_iff.mp h4; have := (hq.triple₁_iff.mp h1).2; linarith
  · have := hq.triple₄_iff.mp h4; have := (hq.triple₃_iff.mp h3).2; linarith

lemma CyclicQuad.endpoints_notMem_openArcs {p₁ p₂ p₃ p₄ : Circle} (hq : CyclicQuad p₁ p₂ p₃ p₄) :
    ∀ x : Circle, (x = p₁ ∨ x = p₂ ∨ x = p₃ ∨ x = p₄) →
      ¬ Circle.IsStrictCyclicTriple p₁ x p₂ ∧
      ¬ Circle.IsStrictCyclicTriple p₂ x p₃ ∧
      ¬ Circle.IsStrictCyclicTriple p₃ x p₄ ∧
      ¬ Circle.IsStrictCyclicTriple p₄ x p₁ := by
  have ha := hq.angleDiff_lt
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact h.ne_one_two rfl
  · intro h; have := (hq.triple₂_iff.mp h).1; rw [Circle.angleDiff_self'] at this; linarith
  · intro h; have := (hq.triple₃_iff.mp h).1; rw [Circle.angleDiff_self'] at this; linarith
  · intro h; exact h.ne_two_three rfl
  · intro h; exact h.ne_two_three rfl
  · intro h; exact h.ne_one_two rfl
  · intro h; have := (hq.triple₃_iff.mp h).1; linarith
  · intro h; have := hq.triple₄_iff.mp h; linarith
  · intro h; have := (hq.triple₁_iff.mp h).2; linarith
  · intro h; exact h.ne_two_three rfl
  · intro h; exact h.ne_one_two rfl
  · intro h; have := hq.triple₄_iff.mp h; linarith
  · intro h; have := (hq.triple₁_iff.mp h).2; linarith
  · intro h; have := (hq.triple₂_iff.mp h).2; linarith
  · intro h; exact h.ne_two_three rfl
  · intro h; exact h.ne_one_two rfl

lemma isStrictCyclicTriple_between_of_wedge {a b c d : Circle}
    (habc : Circle.IsStrictCyclicTriple a b c) (hcda : Circle.IsStrictCyclicTriple c d a) :
    Circle.IsStrictCyclicTriple a b d ∧ Circle.IsStrictCyclicTriple d b c :=
  let hq : CyclicQuad a b c d := ⟨habc, hcda.rotate.rotate⟩
  ⟨hq.triple₁₂₄, hq.rotate.triple₁₂₃.rotate.rotate⟩

lemma closedArc_of_lt {V : Finset Circle} {p q x : Circle} (hx : x ∈ V)
    (htr : Circle.IsStrictCyclicTriple p x q) : x ∈ closedArc V p q :=
  mem_closedArc_iff.mpr (Or.inr (Or.inr ⟨hx, htr⟩))

lemma path_alternating_aux {S : CyclicPolygon} (hS : S.IsStar) {a b : Circle}
    (ha : a ∈ S.vertices) (hb : b ∈ S.vertices) (hab : a ≠ b)
    {A B OA OB : Circle → Prop}
    (hOA_sub : ∀ z, OA z → A z) (hOB_sub : ∀ z, OB z → B z)
    (hEdge0 : S.next a = b → (A a ∧ B b) ∨ (B a ∧ A b))
    (hStart : S.next a ≠ b → (A a ∧ OB (S.next a)) ∨ (B a ∧ OA (S.next a)))
    (hStepOA : ∀ x ∈ pathInt S a b, OA x →
      (S.next x = b → B b) ∧ (S.next x ≠ b → OB (S.next x)))
    (hStepOB : ∀ x ∈ pathInt S a b, OB x →
      (S.next x = b → A b) ∧ (S.next x ≠ b → OA (S.next x))) :
    (∀ v ∈ pathInt S a b, OA v ∨ OB v) ∧
      (∀ e ∈ pathEdges S a b, (A e.1 ∧ B e.2) ∨ (B e.1 ∧ A e.2)) := by
  have hspec := pathLen_spec hS ha hb hab
  have hstep_i : ∀ i : ℕ, 0 < i → i < pathLen S a b →
      OA (S.next^[i] a) ∨ OB (S.next^[i] a) := by
    intro i hi0 hil
    induction i with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Function.iterate_one]
        have hne : S.next a ≠ b := hspec.2.2.2 1 hil
        rcases hStart hne with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr h
        · exact Or.inl h
      · have hkl : k < pathLen S a b := by omega
        have hk_mem : S.next^[k] a ∈ pathInt S a b :=
          mem_pathInt_iff.mpr ⟨k, hk0, hkl, rfl⟩
        have hne : S.next (S.next^[k] a) ≠ b := by
          rw [← Function.iterate_succ_apply' S.next k]
          exact hspec.2.2.2 (k + 1) hil
        rw [Function.iterate_succ_apply']
        rcases ih hk0 hkl with hOA | hOB
        · exact Or.inr ((hStepOA _ hk_mem hOA).2 hne)
        · exact Or.inl ((hStepOB _ hk_mem hOB).2 hne)
  refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨i, hi0, hil, rfl⟩ := mem_pathInt_iff.mp hv
    exact hstep_i i hi0 hil
  · obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he
    dsimp only
    rw [Function.iterate_succ_apply']
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Function.iterate_zero, id_eq]
      by_cases hnb : S.next a = b
      · rw [hnb]; exact hEdge0 hnb
      · rcases hStart hnb with ⟨hA, hOB⟩ | ⟨hB, hOA⟩
        · exact Or.inl ⟨hA, hOB_sub _ hOB⟩
        · exact Or.inr ⟨hB, hOA_sub _ hOA⟩
    · have hx_mem : S.next^[i] a ∈ pathInt S a b := mem_pathInt_iff.mpr ⟨i, hi0, hi, rfl⟩
      rcases hstep_i i hi0 hi with hOA | hOB
      · by_cases hnb : S.next (S.next^[i] a) = b
        · rw [hnb]; exact Or.inl ⟨hOA_sub _ hOA, (hStepOA _ hx_mem hOA).1 hnb⟩
        · exact Or.inl ⟨hOA_sub _ hOA, hOB_sub _ ((hStepOA _ hx_mem hOA).2 hnb)⟩
      · by_cases hnb : S.next (S.next^[i] a) = b
        · rw [hnb]; exact Or.inr ⟨hOB_sub _ hOB, (hStepOB _ hx_mem hOB).1 hnb⟩
        · exact Or.inr ⟨hOB_sub _ hOB, hOA_sub _ ((hStepOB _ hx_mem hOB).2 hnb)⟩

lemma not_areOverlapped_split {p v n x : Circle} (htr : Circle.IsStrictCyclicTriple n x p) :
    ¬ AreOverlapped p v x x v n := by
  rw [areOverlapped_iff_endpoints]
  rintro ⟨_, heq | h1 | h2⟩
  · exact htr.ne_two_three heq.symm
  · exact htr.asymm h1.rotate
  · exact h2.ne_one_two rfl

end FourRegions

end CyclicPolygon

end Papers.arxiv_2601_14585
