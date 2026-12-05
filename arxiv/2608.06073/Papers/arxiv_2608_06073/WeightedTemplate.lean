module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import Papers.arxiv_2608_06073.RootBipartite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Root Obstruction, Digraph Blow-Ups, and Weighted Hall Certificates (`arXiv:2608.06073`)

Root-deficiency obstruction for spanning claws, lexicographic
digraph blow-ups (`blowup`), and weighted Hall certificates with the blow-up deficiency lower
bound, formalized from Jiangdong Ai and Yongxin Lan, *Improved
Bounds for Unavoidable Claws in Tournaments* (`final3__2_.tex`,
`arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.rootDeficiency_le_excess_of_copy`: for any spanning copy of
  `clawDigraph lam` in a finite tournament `T`, `rootDeficiency T (f none) ≤ partitionExcess lam`.
- `Papers.arxiv_2608_06073.blowup`, `Papers.arxiv_2608_06073.blowup_def`,
  `Papers.arxiv_2608_06073.blowup_adj`, `Papers.arxiv_2608_06073.blowup_adj_same`,
  `Papers.arxiv_2608_06073.blowup_adj_ne`, `Papers.arxiv_2608_06073.isTournament_blowup`,
  `Papers.arxiv_2608_06073.exists_blowup_tournament_of_card`: lexicographic digraph blow-up.
- `Papers.arxiv_2608_06073.WeightedHallCertificate`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.totalWeight`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.surplus`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.totalWeight_pos`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.zero_lt_surplus`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.surplus_add_outWeight_le`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.surplus_le_totalWeight_sub_one`,
  `Papers.arxiv_2608_06073.WeightedHallCertificate.le_rootDeficiency_blowup`: weighted Hall
  certificates and blow-up Hall deficiency lower bound.

## Source correspondence

- `final3__2_.tex`:
  - Section 4 (, , lines 222–228):
    `rootDeficiency_le_excess_of_copy`.
  - Section 4 (, , lines 230–243):
    `blowup`, `WeightedHallCertificate`, `WeightedHallCertificate.le_rootDeficiency_blowup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

open Finset

/-! ### 1. Root Deficiency Obstruction for Spanning Claws -/

section RootObstruction

private lemma card_filter_ge_two_fin (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun k : Fin n ↦ 2 ≤ k.1).card = n - 2 := by
  rw [← Fintype.card_fin (n - 2), ← Finset.card_univ]
  refine Finset.card_bij
    (s := (Finset.univ : Finset (Fin n)).filter fun k ↦ 2 ≤ k.1)
    (fun k hk ↦
      (⟨k.1 - 2, by have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩ :
        Fin (n - 2)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_ge : 2 ≤ k₁.1 := (Finset.mem_filter.mp hk₁).2
    have hk₂_ge : 2 ≤ k₂.1 := (Finset.mem_filter.mp hk₂).2
    have hval : k₁.1 - 2 = k₂.1 - 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro a _
    have := a.isLt
    refine ⟨⟨a.1 + 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by dsimp; omega)

private lemma rootDeficiency_le_sum_of_copy_clawOfList {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {L : List ℕ} (hcard : Fintype.card V = L.sum + 1)
    (f : (clawOfList L).Copy T) :
    rootDeficiency T (f none) ≤ (L.map (· - 2)).sum := by
  classical
  let x : V := f none
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [card_clawVertex, hcard]⟩
  let idxSet (i : Fin L.length) : Finset (Fin L[i]) :=
    Finset.univ.filter fun k ↦ f (some ⟨i, k⟩) ∈ rootInFinset T x
  have hk0_pos : ∀ (i : Fin L.length) {k : Fin L[i]}, k ∈ idxSet i → 0 < k.1 := by
    intro i k hk
    by_contra hnot
    have hk0 : k.1 = 0 := by omega
    have hpos : 0 < L[i] := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
    have hkeq : k = ⟨0, hpos⟩ := Fin.ext hk0
    have hroot := clawOfList_copy_adj_root f i hpos
    have hin : T.Adj (f (some ⟨i, k⟩)) x := mem_rootInFinset.mp (Finset.mem_filter.mp hk).2
    rw [hkeq] at hin
    exact hT.isOriented.not_adj_symm hroot hin
  let D : Finset V := Finset.univ.biUnion fun i : Fin L.length ↦
    if h : (idxSet i).Nonempty then {f (some ⟨i, (idxSet i).min' h⟩)} else ∅
  have hD_mem : ∀ q : V, q ∈ D ↔
      ∃ i : Fin L.length, ∃ h : (idxSet i).Nonempty,
        f (some ⟨i, (idxSet i).min' h⟩) = q := by
    intro q
    simp only [D, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hne
      · exact ⟨i, hne, (Finset.mem_singleton.mp hi).symm⟩
      · exact (Finset.notMem_empty q hi).elim
    · rintro ⟨i, hne, rfl⟩
      exact ⟨i, by simp [hne]⟩
  have hD_sub : D ⊆ rootInFinset T x := by
    intro q hq
    obtain ⟨i, hne, rfl⟩ := (hD_mem q).mp hq
    exact (Finset.mem_filter.mp (Finset.min'_mem (idxSet i) hne)).2
  let branchOf (q : D) : Fin L.length := Classical.choose ((hD_mem q.1).mp q.2)
  have branchOf_spec (q : D) :
      ∃ h : (idxSet (branchOf q)).Nonempty,
        f (some ⟨branchOf q, (idxSet (branchOf q)).min' h⟩) = q.1 :=
    Classical.choose_spec ((hD_mem q.1).mp q.2)
  let hbranch (q : D) : (idxSet (branchOf q)).Nonempty := Classical.choose (branchOf_spec q)
  let k₀ (q : D) : Fin L[branchOf q] := (idxSet (branchOf q)).min' (hbranch q)
  have hk₀_pos (q : D) : 0 < (k₀ q).1 :=
    hk0_pos (branchOf q) (Finset.min'_mem _ (hbranch q))
  have hk₀_eq (q : D) : f (some ⟨branchOf q, k₀ q⟩) = q.1 :=
    Classical.choose_spec (branchOf_spec q)
  let j₀ (q : D) : Fin L[branchOf q] :=
    ⟨(k₀ q).1 - 1, by have := hk₀_pos q; have := (k₀ q).isLt; omega⟩
  let g : D → V := fun q ↦ f (some ⟨branchOf q, j₀ q⟩)
  have hcongr_min : ∀ {i₁ i₂ : Fin L.length} (_ : i₁ = i₂)
      (h₁ : (idxSet i₁).Nonempty) (h₂ : (idxSet i₂).Nonempty),
      f (some ⟨i₁, (idxSet i₁).min' h₁⟩) = f (some ⟨i₂, (idxSet i₂).min' h₂⟩) := by
    rintro i₁ _ rfl h₁ h₂
    rfl
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    have hp : (⟨branchOf q₁, j₀ q₁⟩ : Σ i : Fin L.length, Fin L[i]) =
        ⟨branchOf q₂, j₀ q₂⟩ := Option.some.inj (f.injective hq)
    have hbi : branchOf q₁ = branchOf q₂ := congrArg Sigma.fst hp
    exact Subtype.ext ((hk₀_eq q₁).symm.trans ((hcongr_min hbi _ _).trans (hk₀_eq q₂)))
  have hg_adj : ∀ q : D, T.Adj x (g q) ∧ T.Adj (g q) q.1 := by
    intro q
    have hk_pos := hk₀_pos q
    have hk_lt : (k₀ q).1 < L[branchOf q] := (k₀ q).isLt
    have hj1 : (j₀ q).1 + 1 < L[branchOf q] := by
      dsimp only [j₀]
      omega
    have hstep : T.Adj (g q) q.1 := by
      have hadj := clawOfList_copy_adj_step f (branchOf q) (j₀ q).1 hj1
      have hj₀_eq : (⟨(j₀ q).1 + 1, hj1⟩ : Fin L[branchOf q]) = k₀ q :=
        Fin.ext (by dsimp [j₀]; omega)
      rw [hj₀_eq, hk₀_eq q] at hadj
      exact hadj
    have hx_gq : T.Adj x (g q) := by
      have hne_x : x ≠ g q := clawOfList_copy_root_ne_some f ⟨branchOf q, j₀ q⟩
      refine (hT.adj_or_adj hne_x).resolve_right fun hback ↦ ?_
      have hj₀_mem : j₀ q ∈ idxSet (branchOf q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_rootInFinset.mpr hback⟩
      have hle : k₀ q ≤ j₀ q := Finset.min'_le (idxSet (branchOf q)) (j₀ q) hj₀_mem
      have hlt : (j₀ q).1 < (k₀ q).1 := by dsimp [j₀]; omega
      exact Nat.not_le_of_lt hlt hle
    exact ⟨hx_gq, hstep⟩
  have hdef_le : rootDeficiency T x ≤ (rootInFinset T x).card - D.card :=
    rootDeficiency_le_card_sdiff_matching T x hD_sub g hg_inj hg_adj
  let tailFinset (i : Fin L.length) : Finset V :=
    ((Finset.univ : Finset (Fin L[i])).filter fun k ↦ 2 ≤ k.1).image fun k ↦ f (some ⟨i, k⟩)
  have hsdiff_sub : rootInFinset T x \ D ⊆ Finset.univ.biUnion tailFinset := by
    intro v hv
    obtain ⟨hv_in, hv_notD⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, rfl⟩ := hbij.2 v
    cases u with
    | none => exact (hT.isLoopless.not_adj_self x (mem_rootInFinset.mp hv_in)).elim
    | some p =>
      rcases p with ⟨i, k⟩
      have hk_mem : k ∈ idxSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_in⟩
      have hne : (idxSet i).Nonempty := ⟨k, hk_mem⟩
      let k' := (idxSet i).min' hne
      have hk'_pos : 0 < k'.1 := hk0_pos i (Finset.min'_mem (idxSet i) hne)
      have hk'_memD : f (some ⟨i, k'⟩) ∈ D := (hD_mem _).mpr ⟨i, hne, rfl⟩
      have hkne : k ≠ k' := fun heq ↦ hv_notD (heq ▸ hk'_memD)
      have hlt : k' < k := lt_of_le_of_ne (Finset.min'_le (idxSet i) k hk_mem) hkne.symm
      have hk_ge2 : 2 ≤ k.1 := by
        have hlt_val : k'.1 < k.1 := hlt
        omega
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ?_⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ge2⟩, rfl⟩
  have hcard_sdiff : (rootInFinset T x).card - D.card = (rootInFinset T x \ D).card :=
    (Finset.card_sdiff_of_subset hD_sub).symm
  calc
    rootDeficiency T x ≤ (rootInFinset T x).card - D.card := hdef_le
    _ = (rootInFinset T x \ D).card := hcard_sdiff
    _ ≤ (Finset.univ.biUnion tailFinset).card := Finset.card_le_card hsdiff_sub
    _ ≤ ∑ i : Fin L.length, (tailFinset i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin L.length,
          ((Finset.univ : Finset (Fin L[i])).filter fun k ↦ 2 ≤ k.1).card :=
        Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
    _ = ∑ i : Fin L.length, (L[i] - 2) :=
        Finset.sum_congr rfl fun i _ ↦ card_filter_ge_two_fin L[i]
    _ = ∑ i : Fin (L.map (· - 2)).length, (L.map (· - 2))[i] := by
        refine Fintype.sum_equiv (Fin.castOrderIso (List.length_map (· - 2)).symm).toEquiv
          _ _ fun i ↦ ?_
        simp
    _ = (L.map (· - 2)).sum := Fin.sum_univ_getElem (L.map (· - 2))

/-- Root obstruction for spanning claws: if a finite tournament `T` on `m + 1` vertices contains
a copy `f` of `clawDigraph lam`, then the Hall deficiency of `G_{f none}` is at most
`partitionExcess lam`. -/
theorem rootDeficiency_le_excess_of_copy {m : ℕ} {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hcard : Fintype.card V = m + 1) {lam : Nat.Partition m}
    (f : (clawDigraph lam).Copy T) :
    rootDeficiency T (f none) ≤ partitionExcess lam := by
  rw [partitionExcess_eq_sum_sort]
  let f' : (clawOfList (lam.parts.sort (· ≥ ·))).Copy T :=
    { toHom := ⟨fun x ↦ f x, fun {u v} huv ↦ f.map_adj (by rw [clawDigraph_def]; exact huv)⟩
      injective' := f.injective }
  have hcard' : Fintype.card V = (lam.parts.sort (· ≥ ·)).sum + 1 := by
    rw [Nat.Partition.sum_sort_parts, hcard]
  exact rootDeficiency_le_sum_of_copy_clawOfList hT hcard' f'

end RootObstruction

/-! ### 2. Digraph Blow-Ups -/

section Blowup

/-- The lexicographic blow-up of a template digraph `H : Digraph ι` by fiber digraphs
`T : ∀ i : ι, Digraph (V i)` on `Σ i : ι, V i`: arcs between distinct fibers follow `H`, while
arcs inside fiber `i` follow `T i`. -/
def blowup {ι : Type*} {V : ι → Type*} (H : Digraph ι) (T : ∀ i : ι, Digraph (V i)) :
    Digraph (Σ i : ι, V i) where
  Adj p q := H.Adj p.1 q.1 ∨ ∃ h : p.1 = q.1, (T q.1).Adj (h ▸ p.2) q.2

/-- Definitional unfolding of `blowup`. -/
lemma blowup_def {ι : Type*} {V : ι → Type*} (H : Digraph ι) (T : ∀ i : ι, Digraph (V i)) :
    blowup H T = ⟨fun p q ↦ H.Adj p.1 q.1 ∨ ∃ h : p.1 = q.1, (T q.1).Adj (h ▸ p.2) q.2⟩ :=
  rfl

/-- Adjacency characterization for `blowup`. -/
theorem blowup_adj {ι : Type*} {V : ι → Type*} (H : Digraph ι) (T : ∀ i : ι, Digraph (V i))
    (p q : Σ i : ι, V i) :
    (blowup H T).Adj p q ↔ H.Adj p.1 q.1 ∨ ∃ h : p.1 = q.1, (T q.1).Adj (h ▸ p.2) q.2 :=
  .rfl

/-- Inside a single fiber `i` of a loopless template `H`, adjacency in `blowup H T` reduces to
adjacency in `T i`. -/
@[simp, grind =]
theorem blowup_adj_same {ι : Type*} {V : ι → Type*} {H : Digraph ι} (hH : H.IsLoopless)
    (T : ∀ i : ι, Digraph (V i)) (i : ι) (u v : V i) :
    (blowup H T).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (T i).Adj u v := by
  simp [blowup_adj, hH.not_adj_self i]

/-- Between distinct fibers `p.1 ≠ q.1`, adjacency in `blowup H T` reduces to `H.Adj p.1 q.1`. -/
@[simp, grind =]
theorem blowup_adj_ne {ι : Type*} {V : ι → Type*} (H : Digraph ι)
    (T : ∀ i : ι, Digraph (V i)) {p q : Σ i : ι, V i} (hne : p.1 ≠ q.1) :
    (blowup H T).Adj p q ↔ H.Adj p.1 q.1 := by
  simp [blowup_adj, hne]

/-- The blow-up of a tournament `H` by tournaments `T i` is a tournament. -/
theorem isTournament_blowup {ι : Type*} {V : ι → Type*} {H : Digraph ι}
    {T : ∀ i : ι, Digraph (V i)} (hH : H.IsTournament) (hT : ∀ i, (T i).IsTournament) :
    (blowup H T).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun ⟨i, u⟩ h ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [blowup_adj_same hH.isLoopless] at h
    exact (hT i).isLoopless.not_adj_self u h
  · rcases p with ⟨i, u⟩
    rcases q with ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      have huv : u ≠ v := fun heq ↦ hpq (congrArg (Sigma.mk i) heq)
      simpa [blowup_adj_same hH.isLoopless] using (hT i).adj_iff_not_adj huv
    · rw [blowup_adj_ne H T (p := ⟨i, u⟩) (q := ⟨j, v⟩) hij,
        blowup_adj_ne H T (p := ⟨j, v⟩) (q := ⟨i, u⟩) (Ne.symm hij)]
      exact hH.adj_iff_not_adj hij

/-- Construct a blow-up tournament on `Σ i, Fin (sizes i)` of total cardinality `∑ i, sizes i`
using transitive tournaments `Digraph.ofLinearOrder` on each fiber. -/
theorem exists_blowup_tournament_of_card {ι : Type*} [Fintype ι] {H : Digraph ι}
    (hH : H.IsTournament) (sizes : ι → ℕ) :
    ∃ T : ∀ i : ι, Digraph (Fin (sizes i)),
      (∀ i, (T i).IsTournament) ∧
      (blowup H T).IsTournament ∧
      Fintype.card (Σ i, Fin (sizes i)) = ∑ i, sizes i :=
  ⟨fun _ ↦ Digraph.ofLinearOrder inferInstance, fun _ ↦ Digraph.isTournament_ofLinearOrder _,
    isTournament_blowup hH fun _ ↦ Digraph.isTournament_ofLinearOrder _,
    by simp [Fintype.card_sigma]⟩

end Blowup

/-! ### 3. Weighted Hall Certificates and Blow-Up Deficiency Lower Bound -/

section WeightedHall

/-- A weighted Hall certificate on a finite tournament `H` on `Fin q` (`0 < q`): positive
integer weights `weight` and witness subsets `Y i ⊆ N⁻_H(i)` and `Z i ⊆ N⁺_H(i)` with
`Y i → Z i` and strictly positive Hall surplus `a(O_i) < a(Y_i) + a(Z_i)`. -/
@[ext]
structure WeightedHallCertificate where
  /-- Number of classes in the template tournament. -/
  q : ℕ
  /-- The template tournament is nonempty (`0 < q`). -/
  q_pos : 0 < q
  /-- The template tournament `H` on `Fin q`. -/
  H : Digraph (Fin q)
  /-- Proof that `H` is a tournament. -/
  isTournament_H : H.IsTournament
  /-- Positive integer weight `a_i` assigned to each class `i`. -/
  weight : Fin q → ℕ
  /-- Every class weight is strictly positive. -/
  weight_pos : ∀ i, 0 < weight i
  /-- In-neighborhood witness subset `Y_i ⊆ N⁻_H(i)`. -/
  Y : Fin q → Finset (Fin q)
  /-- Out-neighborhood witness subset `Z_i ⊆ N⁺_H(i)`. -/
  Z : Fin q → Finset (Fin q)
  /-- Every element of `Y i` beats `i` in `H`. -/
  Y_subset_in : ∀ i, ∀ j ∈ Y i, H.Adj j i
  /-- `i` beats every element of `Z i` in `H`. -/
  Z_subset_out : ∀ i, ∀ j ∈ Z i, H.Adj i j
  /-- Every element of `Y i` beats every element of `Z i` in `H`. -/
  Y_to_Z : ∀ i, ∀ y ∈ Y i, ∀ z ∈ Z i, H.Adj y z
  /-- Strict surplus `a(O_i) < a(Y_i) + a(Z_i)` at every class `i`. -/
  surplus_pos : ∀ i,
    ∑ j ∈ rootOutFinset H i, weight j < (∑ j ∈ Y i, weight j) + (∑ j ∈ Z i, weight j)

namespace WeightedHallCertificate

/-- Total weight `W = ∑ i, a_i` of a weighted Hall certificate. -/
def totalWeight (c : WeightedHallCertificate) : ℕ :=
  ∑ i : Fin c.q, c.weight i

/-- Definitional unfolding of `WeightedHallCertificate.totalWeight`. -/
lemma totalWeight_def (c : WeightedHallCertificate) :
    c.totalWeight = ∑ i : Fin c.q, c.weight i :=
  rfl

/-- Minimum Hall surplus `ρ = min_i (a(Y_i) + a(Z_i) - a(O_i))` of a weighted Hall certificate. -/
noncomputable def surplus (c : WeightedHallCertificate) : ℕ :=
  (Finset.univ : Finset (Fin c.q)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp c.q_pos))
    fun i ↦ (∑ j ∈ c.Y i, c.weight j) + (∑ j ∈ c.Z i, c.weight j) -
      ∑ j ∈ rootOutFinset c.H i, c.weight j

/-- Definitional unfolding of `WeightedHallCertificate.surplus`. -/
lemma surplus_def (c : WeightedHallCertificate) :
    c.surplus =
      (Finset.univ : Finset (Fin c.q)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp c.q_pos))
        fun i ↦ (∑ j ∈ c.Y i, c.weight j) + (∑ j ∈ c.Z i, c.weight j) -
          ∑ j ∈ rootOutFinset c.H i, c.weight j :=
  rfl

/-- Every weighted Hall certificate has positive total weight. -/
theorem totalWeight_pos (c : WeightedHallCertificate) : 0 < c.totalWeight := by
  let i₀ : Fin c.q := ⟨0, c.q_pos⟩
  have hle : c.weight i₀ ≤ c.totalWeight :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (c.weight_pos i₀) hle

/-- Every weighted Hall certificate has strictly positive surplus. -/
theorem zero_lt_surplus (c : WeightedHallCertificate) : 0 < c.surplus := by
  rw [surplus_def, Finset.lt_inf'_iff]
  intro i _
  have hpos := c.surplus_pos i
  omega

/-- At every class `i`, `c.surplus + a(O_i) ≤ a(Y_i) + a(Z_i)`. -/
theorem surplus_add_outWeight_le (c : WeightedHallCertificate) (i : Fin c.q) :
    c.surplus + ∑ j ∈ rootOutFinset c.H i, c.weight j ≤
      (∑ j ∈ c.Y i, c.weight j) + (∑ j ∈ c.Z i, c.weight j) := by
  have hle : c.surplus ≤
      (∑ j ∈ c.Y i, c.weight j) + (∑ j ∈ c.Z i, c.weight j) -
        ∑ j ∈ rootOutFinset c.H i, c.weight j := by
    rw [surplus_def]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hpos := c.surplus_pos i
  omega

/-- Every weighted Hall certificate satisfies `c.surplus ≤ c.totalWeight - 1`. -/
theorem surplus_le_totalWeight_sub_one (c : WeightedHallCertificate) :
    c.surplus ≤ c.totalWeight - 1 := by
  let i₀ : Fin c.q := ⟨0, c.q_pos⟩
  have hle := c.surplus_add_outWeight_le i₀
  have hZ : c.Z i₀ ⊆ rootOutFinset c.H i₀ :=
    fun j hj ↦ mem_rootOutFinset.mpr (c.Z_subset_out i₀ j hj)
  have hZsum : ∑ j ∈ c.Z i₀, c.weight j ≤ ∑ j ∈ rootOutFinset c.H i₀, c.weight j :=
    Finset.sum_le_sum_of_subset hZ
  have hi₀_not : i₀ ∉ c.Y i₀ :=
    fun hmem ↦ c.isTournament_H.isLoopless.not_adj_self i₀ (c.Y_subset_in i₀ i₀ hmem)
  have hYsub : c.Y i₀ ⊆ Finset.univ.erase i₀ := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hi₀_not (heq ▸ hj), Finset.mem_univ j⟩
  have hYsum : ∑ j ∈ c.Y i₀, c.weight j ≤ ∑ j ∈ Finset.univ.erase i₀, c.weight j :=
    Finset.sum_le_sum_of_subset hYsub
  have hsplit : ∑ j ∈ Finset.univ.erase i₀, c.weight j + c.weight i₀ = c.totalWeight := by
    rw [totalWeight_def]
    exact Finset.sum_erase_add Finset.univ c.weight (Finset.mem_univ i₀)
  have hw := c.weight_pos i₀
  omega

/-- Blow-up Hall deficiency lower bound: in any blow-up `blowup c.H T` with class cardinalities
`c.weight i * m + e i`, every vertex `x` satisfies `(c.surplus : ℤ) * m - ∑ i, e i ≤
rootDeficiency (blowup c.H T) x`. -/
theorem le_rootDeficiency_blowup (c : WeightedHallCertificate)
    {V : Fin c.q → Type*} [∀ i, Fintype (V i)] (T : ∀ i : Fin c.q, Digraph (V i))
    (m : ℕ) (e : Fin c.q → ℕ) (hcard : ∀ i, Fintype.card (V i) = c.weight i * m + e i)
    (x : Σ i, V i) :
    (c.surplus : ℤ) * m - (∑ i, e i : ℕ) ≤ (rootDeficiency (blowup c.H T) x : ℤ) := by
  classical
  rcases x with ⟨i, u⟩
  let 𝒴 : Finset (Σ j, V j) := Finset.univ.filter fun p ↦ p.1 ∈ c.Y i
  let 𝒜 : Finset (Σ j, V j) :=
    Finset.univ.filter fun p ↦ p.1 ∈ rootOutFinset c.H i \ c.Z i
  have hY_sub : 𝒴 ⊆ rootInFinset (blowup c.H T) ⟨i, u⟩ := by
    intro p hp
    have hpY : p.1 ∈ c.Y i := (Finset.mem_filter.mp hp).2
    exact mem_rootInFinset.mpr
      ((blowup_adj c.H T p ⟨i, u⟩).mpr (.inl (c.Y_subset_in i p.1 hpY)))
  have hA_cov : ∀ p : Σ j, V j, (blowup c.H T).Adj ⟨i, u⟩ p →
      (∃ y ∈ 𝒴, (blowup c.H T).Adj p y) → p ∈ 𝒜 := by
    intro p hxp ⟨y, hy, hpy⟩
    have hyY : y.1 ∈ c.Y i := (Finset.mem_filter.mp hy).2
    have hyi : c.H.Adj y.1 i := c.Y_subset_in i y.1 hyY
    have hpi : p.1 ≠ i := by
      intro hpeq
      have hne_py : p.1 ≠ y.1 := hpeq ▸ (c.isTournament_H.isLoopless.ne_of_adj hyi).symm
      have hHpy : c.H.Adj p.1 y.1 := (blowup_adj_ne c.H T hne_py).mp hpy
      rw [hpeq] at hHpy
      exact c.isTournament_H.isOriented.not_adj_symm hyi hHpy
    have hHip : c.H.Adj i p.1 := (blowup_adj_ne c.H T hpi.symm).mp hxp
    have hpO : p.1 ∈ rootOutFinset c.H i := mem_rootOutFinset.mpr hHip
    have hpZ : p.1 ∉ c.Z i := by
      intro hpZ
      have hyZp : c.H.Adj y.1 p.1 := c.Y_to_Z i y.1 hyY p.1 hpZ
      have hne_py : p.1 ≠ y.1 := (c.isTournament_H.isLoopless.ne_of_adj hyZp).symm
      have hHpy : c.H.Adj p.1 y.1 := (blowup_adj_ne c.H T hne_py).mp hpy
      exact c.isTournament_H.isOriented.not_adj_symm hyZp hHpy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hpO, hpZ⟩⟩
  have hdef : 𝒴.card ≤ rootDeficiency (blowup c.H T) ⟨i, u⟩ + 𝒜.card :=
    Nat.sub_le_iff_le_add.mp (le_rootDeficiency_of_finset (blowup c.H T) ⟨i, u⟩ hY_sub hA_cov)
  have hcard_filter : ∀ S : Finset (Fin c.q),
      (Finset.univ.filter fun p : Σ j, V j ↦ p.1 ∈ S).card =
        ∑ j ∈ S, (c.weight j * m + e j) := by
    intro S
    have heq : (Finset.univ.filter fun p : Σ j, V j ↦ p.1 ∈ S) =
        S.sigma fun j ↦ (Finset.univ : Finset (V j)) := by
      ext ⟨j, v⟩
      simp
    rw [heq, Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_univ, hcard j]
  have hY_card : 𝒴.card = (∑ j ∈ c.Y i, c.weight j) * m + ∑ j ∈ c.Y i, e j := by
    rw [hcard_filter, Finset.sum_add_distrib, Finset.sum_mul]
  have hA_card : 𝒜.card =
      (∑ j ∈ rootOutFinset c.H i \ c.Z i, c.weight j) * m +
        ∑ j ∈ rootOutFinset c.H i \ c.Z i, e j := by
    rw [hcard_filter, Finset.sum_add_distrib, Finset.sum_mul]
  have hZ_sub : c.Z i ⊆ rootOutFinset c.H i :=
    fun j hj ↦ mem_rootOutFinset.mpr (c.Z_subset_out i j hj)
  have hO_split :
      (∑ j ∈ rootOutFinset c.H i \ c.Z i, c.weight j) + ∑ j ∈ c.Z i, c.weight j =
        ∑ j ∈ rootOutFinset c.H i, c.weight j :=
    Finset.sum_sdiff hZ_sub
  have hsurplus := c.surplus_add_outWeight_le i
  have hnat_mul :
      c.surplus * m + (∑ j ∈ rootOutFinset c.H i \ c.Z i, c.weight j) * m ≤
        (∑ j ∈ c.Y i, c.weight j) * m := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right m (by omega)
  have he_le : ∑ j ∈ rootOutFinset c.H i \ c.Z i, e j ≤ ∑ j : Fin c.q, e j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [hY_card, hA_card] at hdef
  have hnat_bound :
      c.surplus * m ≤ rootDeficiency (blowup c.H T) ⟨i, u⟩ + ∑ j : Fin c.q, e j := by
    omega
  zify at hnat_bound
  omega

end WeightedHallCertificate

end WeightedHall

end Papers.arxiv_2608_06073
