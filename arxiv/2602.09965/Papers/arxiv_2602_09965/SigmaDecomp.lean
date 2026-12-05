module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2602_09965.SigmaDomination

/-!
# Component Decompositions and Structural Conclusions for $ST_k^2$

Formalizes the second half of Section 7 (`\label{s3}`, lines 371–383) of Italo J. Dejter,
*"List and total colorings of multiset permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`)
under standard Lean axioms:

- Exact `2 * k * (k - 1)` component decomposition `DecompIdx` / `decompEmb` of
  $ST_k^2 \setminus \Sigma_i^k \setminus E_i^k$, inherited efficient colorings, and `k ≥ 4`
  refutation of $k 2^{k-1}$ (`not_occur_formula_four`, `two_mul_mul_pred_lt_mul_pow`,
  Remark `\label{occur}`).
- Structural conclusions for $ST_k^2$ with $2 < k$ (Theorem 23 `\label{app}`): connectedness
  (`connected_induce_compl_sigmaSet`, failing at `k = 2`) and `7`-cycle non-bipartiteness
  (`not_isBipartite_deleteEdges_sigmaEdgeColorClass`).

-/

public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 3. Component Decomposition of $ST_k^2 \setminus \Sigma_i^k \setminus E_i^k$ ($1 < k$) -/

section ComponentDecomposition

/-- Symbol embedding `Fin (k - 1) → Fin k` skipping `b : Fin k` via `Fin.succAbove`. -/
def castPredSucc {k : ℕ} (hk : 1 < k) (b : Fin k) (a : Fin (k - 1)) : Fin k :=
  ((b.cast (by omega : k = (k - 1) + 1)).succAbove a).cast (by omega)

private lemma castPredSucc_ne {k : ℕ} (hk : 1 < k) (b : Fin k) (a : Fin (k - 1)) :
    castPredSucc hk b a ≠ b := fun h ↦ Fin.succAbove_ne (b.cast (by omega)) a
  (Fin.ext (by simpa [castPredSucc] using congrArg Fin.val h))

private lemma castPredSucc_inj {k : ℕ} (hk : 1 < k) (b : Fin k) :
    Function.Injective (castPredSucc hk b) := fun _ _ h ↦ Fin.succAbove_right_injective
  (Fin.ext (by simpa [castPredSucc] using congrArg Fin.val h))

private lemma exists_castPredSucc_eq {k : ℕ} (hk : 1 < k) {b c : Fin k} (hcb : c ≠ b) :
    ∃ a : Fin (k - 1), castPredSucc hk b a = c := by
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := c.cast (by omega : k = (k - 1) + 1))
    (y := b.cast (by omega : k = (k - 1) + 1))
    (fun h ↦ hcb (Fin.ext (by simpa using congrArg Fin.val h)))
  exact ⟨a, Fin.ext (by simpa [castPredSucc] using congrArg Fin.val ha)⟩

/-- Component index type `Fin k × {q : Fin (2 * k) // q ≠ 0 ∧ q ≠ i}` indexing the
`2 * k * (k - 1)` copies of `ST_{k-1}^2`. -/
abbrev DecompIdx (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) : Type :=
  Fin k × {q : Fin (2 * k) // q ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩ ∧ q ≠ i}

/-- Definitional unfolding of `DecompIdx`. -/
theorem decompIdx_def (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) :
    DecompIdx k hk i =
      (Fin k × {q : Fin (2 * k) // q ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩ ∧ q ≠ i}) := by rfl

/-- Exact cardinality `2 * k * (k - 1)` of the component index set `DecompIdx k hk i`. -/
theorem card_decompIdx {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    Fintype.card (DecompIdx k hk i) = 2 * k * (k - 1) := by
  let z0 : Fin (2 * k) := ⟨0, Nat.mul_pos two_pos (by omega)⟩
  have hsub : Fintype.card {q : Fin (2 * k) // q ≠ z0 ∧ q ≠ i} = 2 * k - 2 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun q : Fin (2 * k) ↦ q ≠ z0 ∧ q ≠ i) =
      (Finset.univ.erase z0).erase i by ext q; simp [Finset.mem_erase, and_comm],
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  rw [Fintype.card_prod, Fintype.card_fin, hsub, show 2 * k - 2 = 2 * (k - 1) by omega]; ring

/-- The `(k - 1) * 2` remaining position indices in `Fin (k * 2)` after removing `q'` and `i'`.
-/
def decompPosFinset (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) (idx : DecompIdx k hk i) :
    Finset (Fin (k * 2)) :=
  Finset.univ.filter fun p ↦ p ≠ idx.2.1.cast (Nat.mul_comm 2 k) ∧ p ≠ i.cast (Nat.mul_comm 2 k)

@[simp, grind =] theorem mem_decompPosFinset_iff {k : ℕ} {hk : 1 < k} {i : Fin (2 * k)}
    {idx : DecompIdx k hk i} {p : Fin (k * 2)} :
    p ∈ decompPosFinset k hk i idx ↔
      p ≠ idx.2.1.cast (Nat.mul_comm 2 k) ∧ p ≠ i.cast (Nat.mul_comm 2 k) := by
  simp [decompPosFinset]

/-- Exact cardinality `(k - 1) * 2` of `decompPosFinset`. -/
theorem card_decompPosFinset (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) (idx : DecompIdx k hk i) :
    (decompPosFinset k hk i idx).card = (k - 1) * 2 := by
  let q' : Fin (k * 2) := idx.2.1.cast (Nat.mul_comm 2 k)
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  have hqi' : q' ≠ i' := fun h ↦ idx.2.2.2 (Fin.ext (by simpa [q', i'] using congrArg Fin.val h))
  rw [show decompPosFinset k hk i idx = (Finset.univ.erase i').erase q' by
    ext p; simp [decompPosFinset, Finset.mem_erase, q', i'],
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hqi', Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- Order-preserving bijection `Fin ((k - 1) * 2) ≃o decompPosFinset k hk i idx`. -/
def decompPosEquiv (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) (idx : DecompIdx k hk i) :
    Fin ((k - 1) * 2) ≃o {p : Fin (k * 2) // p ∈ decompPosFinset k hk i idx} :=
  (decompPosFinset k hk i idx).orderIsoOfFin (card_decompPosFinset k hk i idx)

/-- Position `0` maps to position `0` under `decompPosEquiv` whenever `i ≠ 0`. -/
theorem decompPosEquiv_zero {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    (decompPosEquiv k hk i idx (MultisetPerm.zeroFin (by omega : 0 < k - 1) two_pos)).1 =
      MultisetPerm.zeroFin (by omega : 0 < k) two_pos := by
  let z' := MultisetPerm.zeroFin (by omega : 0 < k - 1) two_pos
  let z := MultisetPerm.zeroFin (by omega : 0 < k) two_pos
  have hz_mem : z ∈ decompPosFinset k hk i idx := mem_decompPosFinset_iff.mpr
    ⟨fun h ↦ idx.2.2.1 (Fin.ext (by simpa [z] using (congrArg Fin.val h).symm)),
     fun h ↦ hi (Fin.ext (by simpa [z] using (congrArg Fin.val h).symm))⟩
  let e := decompPosEquiv k hk i idx; by_contra hne
  have hlt_sub : (⟨z, hz_mem⟩ : {p : Fin (k * 2) // p ∈ decompPosFinset k hk i idx}) < e z' := by
    change z < (e z').1; rw [Fin.lt_def]
    have hvn : z.val ≠ (e z').1.val := fun h ↦ hne (Fin.ext h.symm)
    simp only [z, MultisetPerm.val_zeroFin] at hvn ⊢; omega
  have hlt : e.symm ⟨z, hz_mem⟩ < z' := by simpa [e] using e.symm.strictMono hlt_sub
  rw [Fin.lt_def, MultisetPerm.val_zeroFin] at hlt; exact Nat.not_lt_zero _ hlt

/-- Embedding `w : MultisetPerm (k - 1) 2` into `MultisetPerm k 2` at `idx = (b, q)`. -/
def decompWord (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) : MultisetPerm k 2 where
  toFun p := if hp : p ∈ decompPosFinset k hk i idx then
      castPredSucc hk idx.1 (w ((decompPosEquiv k hk i idx).symm ⟨p, hp⟩)) else idx.1
  card_filter_eq c := by
    let S := decompPosFinset k hk i idx; let e := decompPosEquiv k hk i idx
    by_cases hcb : c = idx.1
    · subst hcb
      rw [show (Finset.univ.filter fun p : Fin (k * 2) ↦
          (if hp : p ∈ S then castPredSucc hk idx.1 (w (e.symm ⟨p, hp⟩)) else idx.1) = idx.1) =
          Sᶜ by ext p; by_cases hp : p ∈ S <;> simp [hp, castPredSucc_ne],
        Finset.card_compl, Fintype.card_fin, card_decompPosFinset]; omega
    · obtain ⟨a, rfl⟩ := exists_castPredSucc_eq hk hcb; symm
      refine (w.card_filter_coe_eq a).symm.trans (Finset.card_bij (fun r _ ↦ (e r).1) ?_ ?_ ?_)
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [dite_eq_left (e r).2]; change castPredSucc hk idx.1 (w (e.symm (e r))) = _
        rw [e.symm_apply_apply, hr]
      · exact fun _ _ _ _ h ↦ e.injective (Subtype.ext h)
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hps : p ∈ S := by_contra fun hn ↦
          castPredSucc_ne hk idx.1 a (by rw [dite_eq_right hn] at hp; exact hp.symm)
        rw [dite_eq_left hps] at hp
        exact ⟨e.symm ⟨p, hps⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using castPredSucc_inj hk idx.1 hp⟩, by simp⟩

@[simp, grind =] theorem decompWord_apply_decompPosEquiv (k : ℕ) (hk : 1 < k) (i : Fin (2 * k))
    (idx : DecompIdx k hk i) (w : MultisetPerm (k - 1) 2) (r : Fin ((k - 1) * 2)) :
    decompWord k hk i idx w (decompPosEquiv k hk i idx r).1 = castPredSucc hk idx.1 (w r) := by
  change (if hp : (decompPosEquiv k hk i idx r).1 ∈ decompPosFinset k hk i idx then
      castPredSucc hk idx.1 (w ((decompPosEquiv k hk i idx).symm ⟨_, hp⟩)) else idx.1) = _
  rw [dite_eq_left (decompPosEquiv k hk i idx r).2]; simp

@[simp, grind =] theorem decompWord_apply_i (k : ℕ) (hk : 1 < k) (i : Fin (2 * k))
    (idx : DecompIdx k hk i) (w : MultisetPerm (k - 1) 2) :
    decompWord k hk i idx w (i.cast (Nat.mul_comm 2 k)) = idx.1 := by
  change (if hp : i.cast (Nat.mul_comm 2 k) ∈ decompPosFinset k hk i idx then _ else idx.1) = _
  rw [dite_eq_right (fun hp ↦ (mem_decompPosFinset_iff.mp hp).2 rfl)]

@[simp, grind =] theorem decompWord_apply_snd (k : ℕ) (hk : 1 < k) (i : Fin (2 * k))
    (idx : DecompIdx k hk i) (w : MultisetPerm (k - 1) 2) :
    decompWord k hk i idx w (idx.2.1.cast (Nat.mul_comm 2 k)) = idx.1 := by
  change (if hp : idx.2.1.cast (Nat.mul_comm 2 k) ∈ decompPosFinset k hk i idx then
      _ else idx.1) = _
  rw [dite_eq_right (fun hp ↦ (mem_decompPosFinset_iff.mp hp).1 rfl)]

theorem decompWord_apply_zeroFin (k : ℕ) (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) :
    decompWord k hk i idx w (MultisetPerm.zeroFin (by omega : 0 < k) two_pos) =
      castPredSucc hk idx.1 (w (MultisetPerm.zeroFin (by omega : 0 < k - 1) two_pos)) := by
  rw [← decompPosEquiv_zero hk hi idx, decompWord_apply_decompPosEquiv]

/-- Every `decompWord k hk i idx w` lies outside `MultisetPerm.sigmaSet k _ i`. -/
theorem decompWord_notMem_sigmaSet (k : ℕ) (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) :
    decompWord k hk i idx w ∉ MultisetPerm.sigmaSet k (by omega : 0 < k) i := by
  rw [MultisetPerm.mem_sigmaSet_iff]
  change decompWord k hk i idx w (MultisetPerm.zeroFin (by omega : 0 < k) two_pos) ≠
    decompWord k hk i idx w (i.cast (Nat.mul_comm 2 k))
  rw [decompWord_apply_zeroFin k hk hi idx w, decompWord_apply_i]; exact castPredSucc_ne hk idx.1 _

private lemma decompWord_swapZero {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) (r : Fin ((k - 1) * 2)) :
    decompWord k hk i idx (w.swapZero (by omega : 0 < k - 1) two_pos r) =
      (decompWord k hk i idx w).swapZero (by omega : 0 < k) two_pos
        (decompPosEquiv k hk i idx r).1 := by
  let z := MultisetPerm.zeroFin (by omega : 0 < k) two_pos
  let z' := MultisetPerm.zeroFin (by omega : 0 < k - 1) two_pos
  let e := decompPosEquiv k hk i idx; have hez : (e z').1 = z := decompPosEquiv_zero hk hi idx
  refine MultisetPerm.ext fun p ↦ ?_; by_cases hp : p ∈ decompPosFinset k hk i idx
  · obtain ⟨s, hs⟩ := e.surjective ⟨p, hp⟩
    have hps : p = (e s).1 := congrArg Subtype.val hs.symm; subst hps
    rw [decompWord_apply_decompPosEquiv, MultisetPerm.swapZero_apply, MultisetPerm.swapZero_apply]
    by_cases hsz : s = z'
    · subst hsz; rw [Equiv.swap_apply_left, hez, Equiv.swap_apply_left,
        decompWord_apply_decompPosEquiv]
    · by_cases hsr : s = r
      · subst hsr; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        change castPredSucc hk idx.1 (w z') = decompWord k hk i idx w z
        rw [← hez, decompWord_apply_decompPosEquiv]
      · rw [Equiv.swap_apply_of_ne_of_ne hsz hsr, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hsz (e.injective (Subtype.ext (h.trans hez.symm))))
          (fun h ↦ hsr (e.injective (Subtype.ext h))), decompWord_apply_decompPosEquiv]
  · have hpz : p ≠ z := fun h ↦ hp (by rw [h, ← hez]; exact (e z').2)
    have hpr : p ≠ (e r).1 := fun h ↦ hp (by rw [h]; exact (e r).2)
    rw [MultisetPerm.swapZero_apply_of_ne (by omega : 0 < k) two_pos _ hpz hpr]
    change (if hp' : p ∈ decompPosFinset k hk i idx then _ else idx.1) =
      if hp' : p ∈ decompPosFinset k hk i idx then _ else idx.1
    rw [dite_eq_right hp, dite_eq_right hp]

/-- Graph embedding of `starTranspositionGraph (k - 1) 2` into `starTranspositionGraph k 2`. -/
def decompStarEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    starTranspositionGraph (k - 1) 2 ↪g starTranspositionGraph k 2 where
  toFun := decompWord k hk i idx
  inj' w₁ w₂ h := MultisetPerm.ext fun r ↦ by
    have h' := congrArg (fun v : MultisetPerm k 2 ↦ v (decompPosEquiv k hk i idx r).1) h
    rw [decompWord_apply_decompPosEquiv, decompWord_apply_decompPosEquiv] at h'
    exact castPredSucc_inj hk idx.1 h'
  map_rel_iff' {w₁ w₂} := by
    change (starTranspositionGraph k 2).Adj (decompWord k hk i idx w₁)
        (decompWord k hk i idx w₂) ↔ (starTranspositionGraph (k - 1) 2).Adj w₁ w₂
    have hk0 : 0 < k := by omega
    have hk1 : 0 < k - 1 := by omega
    let e := decompPosEquiv k hk i idx
    have hez : (e (MultisetPerm.zeroFin hk1 two_pos)).1 = MultisetPerm.zeroFin hk0 two_pos :=
      decompPosEquiv_zero hk hi idx
    rw [starTranspositionGraph_adj_iff hk0 two_pos, starTranspositionGraph_adj_iff hk1 two_pos]
    constructor
    · rintro ⟨j, hjz, hne, hswap⟩
      have hnot : ∀ {p : Fin (k * 2)}, decompWord k hk i idx w₁ p = idx.1 → j ≠ p :=
        fun hp₁ heq ↦ by
          have hv0 := congrArg (· (MultisetPerm.zeroFin hk0 two_pos)) hswap
          rw [decompWord_apply_zeroFin k hk hi idx w₂, MultisetPerm.swapZero_apply_zeroFin,
            heq, hp₁] at hv0; exact castPredSucc_ne hk idx.1 _ hv0
      let r : Fin ((k - 1) * 2) := e.symm ⟨j, mem_decompPosFinset_iff.mpr
        ⟨hnot (decompWord_apply_snd k hk i idx w₁), hnot (decompWord_apply_i k hk i idx w₁)⟩⟩
      have her : (e r).1 = j := congrArg Subtype.val (e.apply_symm_apply _)
      refine ⟨r, fun hrz ↦ hjz (by rw [← her, hrz, hez]), fun heqw ↦ hne ?_, ?_⟩
      · rw [decompWord_apply_zeroFin k hk hi idx w₁, ← her, decompWord_apply_decompPosEquiv, heqw]
      · refine MultisetPerm.ext fun s ↦ castPredSucc_inj hk idx.1 ?_
        have hs := congrArg (fun v : MultisetPerm k 2 ↦ v (e s).1) hswap
        rwa [← her, ← decompWord_swapZero hk hi idx w₁ r, decompWord_apply_decompPosEquiv,
          decompWord_apply_decompPosEquiv] at hs
    · rintro ⟨r, hrz, hne, rfl⟩
      refine ⟨(e r).1, fun h ↦ hrz (e.injective (Subtype.ext (h.trans hez.symm))), ?_,
        decompWord_swapZero hk hi idx w₁ r⟩
      rw [decompWord_apply_zeroFin k hk hi idx w₁, decompWord_apply_decompPosEquiv]
      exact fun h ↦ hne (castPredSucc_inj hk idx.1 h)

@[simp, grind =] theorem decompStarEmb_apply {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) : decompStarEmb hk hi idx w = decompWord k hk i idx w := by rfl

/-- Graph embedding of `starTranspositionGraph (k - 1) 2` into the `idx`-component of
`((starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k _ i)).induce (sigmaSet k _ i)ᶜ`.
-/
def decompEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    starTranspositionGraph (k - 1) 2 ↪g
      ((starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k (by omega) i)).induce
        (MultisetPerm.sigmaSet k (by omega) i)ᶜ where
  toFun w := ⟨decompWord k hk i idx w, decompWord_notMem_sigmaSet k hk hi idx w⟩
  inj' w₁ w₂ h := (decompStarEmb hk hi idx).injective (congrArg Subtype.val h)
  map_rel_iff' {w₁ w₂} := by
    simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj]; constructor
    · rintro ⟨hadj, _⟩; exact (decompStarEmb hk hi idx).map_rel_iff.mp hadj
    · intro hadj; refine ⟨(decompStarEmb hk hi idx).map_rel_iff.mpr hadj, fun hmem ↦ ?_⟩
      have hswap : decompWord k hk i idx w₂ =
          (decompWord k hk i idx w₁).swapZero (by omega) two_pos (i.cast (Nat.mul_comm 2 k)) :=
        ((mk'_mem_sigmaEdgeColorClass_iff (k := k) (by omega)).mp hmem).2
      have hv := congrArg (· (i.cast (Nat.mul_comm 2 k))) hswap
      rw [decompWord_apply_i, MultisetPerm.swapZero_apply_self,
        decompWord_apply_zeroFin k hk hi idx w₁] at hv; exact castPredSucc_ne hk idx.1 _ hv.symm

@[simp, grind =] theorem decompEmb_apply {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w : MultisetPerm (k - 1) 2) : (decompEmb hk hi idx w).1 = decompWord k hk i idx w := by rfl

/-- Membership characterization for `Set.range (decompEmb hk hi idx)`. -/
theorem mem_range_decompEmb_iff {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (u : ↑(MultisetPerm.sigmaSet k (by omega) i)ᶜ) :
    u ∈ Set.range (decompEmb hk hi idx) ↔
      u.1 (i.cast (Nat.mul_comm 2 k)) = idx.1 ∧
        u.1 (idx.2.1.cast (Nat.mul_comm 2 k)) = idx.1 := by
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  let q' : Fin (k * 2) := idx.2.1.cast (Nat.mul_comm 2 k)
  have hqi' : q' ≠ i' := fun h ↦ idx.2.2.2 (Fin.ext (by simpa [q', i'] using congrArg Fin.val h))
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨decompWord_apply_i k hk i idx w, decompWord_apply_snd k hk i idx w⟩
  · rintro ⟨hui, huq⟩; let S := decompPosFinset k hk i idx; let e := decompPosEquiv k hk i idx
    have hnot_b : ∀ p ∈ S, u.1 p ≠ idx.1 := fun p hp heq ↦ by
      have hp' := mem_decompPosFinset_iff.mp hp
      have hle := Finset.card_le_card (show {p, i', q'} ⊆ Finset.univ.filter
        (fun m : Fin (k * 2) ↦ u.1 m = idx.1) by
          intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and] at hm ⊢; rcases hm with rfl | rfl | rfl <;> assumption)
      rw [u.1.card_filter_coe_eq idx.1,
        Finset.card_insert_of_notMem (by simp [i', q', hp'.2, hp'.1]),
        Finset.card_pair hqi'.symm] at hle; omega
    have hex_a : ∀ p ∈ S, ∃ a : Fin (k - 1), castPredSucc hk idx.1 a = u.1 p :=
      fun p hp ↦ exists_castPredSucc_eq hk (hnot_b p hp)
    let wFun : Fin ((k - 1) * 2) → Fin (k - 1) :=
      fun r ↦ Classical.choose (hex_a (e r).1 (e r).2)
    have hwSpec : ∀ r, castPredSucc hk idx.1 (wFun r) = u.1 (e r).1 :=
      fun r ↦ Classical.choose_spec (hex_a (e r).1 (e r).2)
    let w : MultisetPerm (k - 1) 2 :=
      { toFun := wFun
        card_filter_eq := fun a ↦ (Finset.card_bij (fun r _ ↦ (e r).1)
          (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [← (Finset.mem_filter.mp hr).2, hwSpec r]⟩)
          (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq))
          (fun p hp ↦ by
            have hup : u.1 p = castPredSucc hk idx.1 a := (Finset.mem_filter.mp hp).2
            have hpS : p ∈ S := mem_decompPosFinset_iff.mpr
              ⟨fun h ↦ castPredSucc_ne hk idx.1 a (by rw [← hup, h, huq]),
               fun h ↦ castPredSucc_ne hk idx.1 a (by rw [← hup, h, hui])⟩
            exact ⟨e.symm ⟨p, hpS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              castPredSucc_inj hk idx.1 (by rw [hwSpec]; simpa using hup)⟩, by simp⟩)).trans
          (u.1.card_filter_coe_eq (castPredSucc hk idx.1 a)) }
    refine ⟨w, Subtype.ext (MultisetPerm.ext fun p ↦ ?_)⟩
    by_cases hp : p ∈ S
    · have hpr : p = (e (e.symm ⟨p, hp⟩)).1 :=
        (congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)).symm
      rw [hpr, decompEmb_apply, decompWord_apply_decompPosEquiv]
      change castPredSucc hk idx.1 (wFun _) = _; rw [hwSpec]
    · by_cases hpq : p = q'
      · rw [hpq, decompEmb_apply, decompWord_apply_snd, huq]
      · have hpi : p = i' := by_contra fun hpi ↦ hp (mem_decompPosFinset_iff.mpr ⟨hpq, hpi⟩)
        rw [hpi, decompEmb_apply, decompWord_apply_i, hui]

/-- The `2 * k * (k - 1)` component images are pairwise disjoint across `idx : DecompIdx`. -/
theorem pairwiseDisjoint_range_decompEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    (Set.univ : Set (DecompIdx k hk i)).PairwiseDisjoint
      (fun idx ↦ Set.range (decompEmb hk hi idx)) := by
  intro idx₁ _ idx₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨h1i, h1q⟩ := (mem_range_decompEmb_iff hk hi idx₁ u).mp hu₁
  obtain ⟨h2i, h2q⟩ := (mem_range_decompEmb_iff hk hi idx₂ u).mp hu₂
  have hb : idx₁.1 = idx₂.1 := h1i.symm.trans h2i
  refine hne (Prod.ext hb (by_contra fun hqne ↦ ?_))
  have hqv : idx₁.2.1.cast (Nat.mul_comm 2 k) ≠ idx₂.2.1.cast (Nat.mul_comm 2 k) :=
    fun h ↦ hqne (Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h)))
  have h1n : i.cast (Nat.mul_comm 2 k) ≠ idx₁.2.1.cast (Nat.mul_comm 2 k) :=
    fun h ↦ idx₁.2.2.2 (Fin.ext (by simpa using (congrArg Fin.val h).symm))
  have h2n : i.cast (Nat.mul_comm 2 k) ≠ idx₂.2.1.cast (Nat.mul_comm 2 k) :=
    fun h ↦ idx₂.2.2.2 (Fin.ext (by simpa using (congrArg Fin.val h).symm))
  have hcard := Finset.card_le_card (show {i.cast (Nat.mul_comm 2 k),
      idx₁.2.1.cast (Nat.mul_comm 2 k), idx₂.2.1.cast (Nat.mul_comm 2 k)} ⊆
      Finset.univ.filter (fun p : Fin (k * 2) ↦ u.1 p = idx₁.1) by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with rfl | rfl | rfl <;> [exact h1i; exact h1q; exact h2q.trans hb.symm])
  rw [u.1.card_filter_coe_eq idx₁.1, Finset.card_insert_of_notMem (by simp [h1n, h2n]),
    Finset.card_pair hqv] at hcard; omega

/-- The `2 * k * (k - 1)` component images cover all of `(MultisetPerm.sigmaSet k _ i)ᶜ`. -/
theorem iUnion_range_decompEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    (⋃ idx : DecompIdx k hk i, Set.range (decompEmb hk hi idx)) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let z := MultisetPerm.zeroFin (by omega : 0 < k) two_pos
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k); let b := u.1 i'; have hui : u.1 z ≠ b := u.2
  let S : Finset (Fin (k * 2)) := Finset.univ.filter fun p ↦ u.1 p = b
  have hcard : (S.erase i').card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩ : i' ∈ S),
      u.1.card_filter_coe_eq b]
  obtain ⟨q', hq'⟩ := Finset.card_eq_one.mp hcard
  have hq'm : q' ∈ S.erase i' := hq' ▸ Finset.mem_singleton_self q'
  have huq' : u.1 q' = b := (Finset.mem_filter.mp (Finset.mem_erase.mp hq'm).2).2
  let q : Fin (2 * k) := q'.cast (Nat.mul_comm k 2)
  exact ⟨(b, ⟨q, fun h ↦ hui ((Fin.ext (by simpa [q, z] using (congrArg Fin.val h).symm) :
    z = q') ▸ huq'), fun h ↦ (Finset.mem_erase.mp hq'm).1
    (Fin.ext (by simpa [q, i'] using congrArg Fin.val h))⟩),
    (mem_range_decompEmb_iff hk hi _ u).mpr ⟨rfl, by simpa [q] using huq'⟩⟩

/-- No edge of `(ST_k^2 \ E_i^k)[(Σ_i^k)ᶜ]` joins vertices from distinct components `idx₁ ≠ idx₂`.
-/
theorem eq_of_adj_decompEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩)
    {idx₁ idx₂ : DecompIdx k hk i} {w₁ w₂ : MultisetPerm (k - 1) 2}
    (hadj : (((starTranspositionGraph k 2).deleteEdges
        (sigmaEdgeColorClass k (by omega) i)).induce
          (MultisetPerm.sigmaSet k (by omega) i)ᶜ).Adj
        (decompEmb hk hi idx₁ w₁) (decompEmb hk hi idx₂ w₂)) : idx₁ = idx₂ := by
  have hk0 : 0 < k := by omega
  simp only [comap_adj, Function.Embedding.coe_subtype, deleteEdges_adj] at hadj
  obtain ⟨j, _, _, heq⟩ := (starTranspositionGraph_adj_iff hk0 two_pos).mp hadj.1
  simp only [decompEmb_apply] at heq
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  let q₁' : Fin (k * 2) := idx₁.2.1.cast (Nat.mul_comm 2 k)
  have hi_ne : i' ≠ MultisetPerm.zeroFin hk0 two_pos :=
    fun h ↦ hi (Fin.ext (by simpa [i'] using congrArg Fin.val h))
  have hq₁_ne : q₁' ≠ MultisetPerm.zeroFin hk0 two_pos :=
    fun h ↦ idx₁.2.2.1 (Fin.ext (by simpa [q₁'] using congrArg Fin.val h))
  have hji' : j ≠ i' := by
    rintro rfl; apply hadj.2; rw [decompEmb_apply, decompEmb_apply, mk'_mem_sigmaEdgeColorClass_iff]
    exact ⟨decompWord_notMem_sigmaSet k hk hi idx₁ w₁, heq⟩
  have hjq₁' : j ≠ q₁' := by
    rintro rfl; apply decompWord_notMem_sigmaSet k hk hi idx₂ w₂
    rw [MultisetPerm.mem_sigmaSet_iff]
    change (decompWord k hk i idx₂ w₂) (MultisetPerm.zeroFin hk0 two_pos) =
      (decompWord k hk i idx₂ w₂) i'
    rw [heq, MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ hi_ne hji'.symm,
      decompWord_apply_snd, decompWord_apply_i]
  by_contra hne
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_range_decompEmb hk hi (Set.mem_univ idx₁) (Set.mem_univ idx₂) hne)
    ((mem_range_decompEmb_iff hk hi idx₁ _).mpr
      ⟨by rw [decompEmb_apply, heq, MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ hi_ne hji'.symm,
        decompWord_apply_i],
       by rw [decompEmb_apply, heq,
        MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ hq₁_ne hjq₁'.symm,
        decompWord_apply_snd]⟩) ⟨w₂, rfl⟩

/-- The `2 * k - 3` palette colors remaining after removing `idx.2.1 - 1` and `i - 1`. -/
def decompColorFinset (k : ℕ) (hk : 1 < k) (i : Fin (2 * k)) (idx : DecompIdx k hk i) :
    Finset (Fin (2 * k - 1)) :=
  Finset.univ.filter fun c ↦ c ≠ ⟨idx.2.1.val - 1, by omega⟩ ∧ c ≠ ⟨i.val - 1, by omega⟩

private lemma card_decompColorFinset (k : ℕ) (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    (decompColorFinset k hk i idx).card = 2 * k - 3 := by
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hq0 : idx.2.1.val ≠ 0 := fun h ↦ idx.2.2.1 (Fin.ext h)
  let c₁ : Fin (2 * k - 1) := ⟨i.val - 1, by omega⟩
  let c₂ : Fin (2 * k - 1) := ⟨idx.2.1.val - 1, by omega⟩
  have hne : c₂ ≠ c₁ := fun h ↦ idx.2.2.2 (Fin.ext (by
    have hv := congrArg Fin.val h; simp only [c₁, c₂] at hv; omega))
  rw [show decompColorFinset k hk i idx = (Finset.univ.erase c₁).erase c₂ by
    ext c; simp [decompColorFinset, Finset.mem_erase, c₁, c₂],
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- Order-preserving bijection between `Fin (2 * k - 3)` and `decompColorFinset k hk i idx`. -/
def decompColorEquiv (k : ℕ) (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    Fin (2 * k - 3) ≃o {c : Fin (2 * k - 1) // c ∈ decompColorFinset k hk i idx} :=
  (decompColorFinset k hk i idx).orderIsoOfFin (card_decompColorFinset k hk hi idx)

private lemma decompStar_totalColoring_mem_colorFinset {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (x : MultisetPerm (k - 1) 2 ⊕ (starTranspositionGraph (k - 1) 2).edgeSet) :
    starTotalColoringTwo (Nat.zero_lt_of_lt hk) (totalGraphEmb (decompStarEmb hk hi idx) x) ∈
      decompColorFinset k hk i idx := by
  have hk0 : 0 < k := by omega
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hq0 : idx.2.1.val ≠ 0 := fun h ↦ idx.2.2.1 (Fin.ext h)
  simp only [decompColorFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases x with w | ⟨e, he⟩
  · rw [totalGraphEmb_inl, decompStarEmb_apply]
    let c := starTotalColoringTwo hk0 (Sum.inl (decompWord k hk i idx w))
    have hmem : decompWord k hk i idx w ∈ MultisetPerm.sigmaSet k hk0 ⟨c.val + 1, by omega⟩ := by
      rw [← colorClass_starTotalColoringTwo_eq_sigmaSet hk0 c]; rfl
    refine ⟨fun hcq ↦ ?_, fun hci ↦ ?_⟩
    · have hcv : c.val = idx.2.1.val - 1 := congrArg Fin.val hcq
      rw [show (⟨c.val + 1, by omega⟩ : Fin (2 * k)) = idx.2.1 from Fin.ext (by dsimp; omega),
        MultisetPerm.mem_sigmaSet_iff] at hmem
      change decompWord k hk i idx w (MultisetPerm.zeroFin hk0 two_pos) =
        decompWord k hk i idx w (idx.2.1.cast (Nat.mul_comm 2 k)) at hmem
      rw [decompWord_apply_zeroFin k hk hi idx w, decompWord_apply_snd] at hmem
      exact castPredSucc_ne hk idx.1 _ hmem
    · have hcv : c.val = i.val - 1 := congrArg Fin.val hci
      rw [show (⟨c.val + 1, by omega⟩ : Fin (2 * k)) = i from Fin.ext (by dsimp; omega)] at hmem
      exact decompWord_notMem_sigmaSet k hk hi idx w hmem
  · rw [totalGraphEmb_inr]; induction e using Sym2.ind with | _ w₁ w₂ =>
    have hadj : (starTranspositionGraph (k - 1) 2).Adj w₁ w₂ := he
    obtain ⟨r, hrz, _, hw₂⟩ := (starTranspositionGraph_adj_iff (by omega : 0 < k - 1) two_pos).mp
      hadj
    let j := (decompPosEquiv k hk i idx r).1
    have hadj' : (starTranspositionGraph k 2).Adj
        (decompWord k hk i idx w₁) ((decompWord k hk i idx w₁).swapZero hk0 two_pos j) := by
      rw [← decompWord_swapZero hk hi idx w₁ r]
      exact (decompStarEmb hk hi idx).map_rel_iff.mpr (hw₂ ▸ hadj)
    have hmap : ((decompStarEmb hk hi idx).mapEdgeSet ⟨s(w₁, w₂), he⟩ :
          (starTranspositionGraph k 2).edgeSet) =
        ⟨s(decompWord k hk i idx w₁, (decompWord k hk i idx w₁).swapZero hk0 two_pos j),
          hadj'⟩ := Subtype.ext <| by
      change Sym2.map (decompStarEmb hk hi idx) s(w₁, w₂) = _
      rw [Sym2.map_mk, decompStarEmb_apply, decompStarEmb_apply, hw₂,
        decompWord_swapZero hk hi idx w₁ r]
    have hval : (starTotalColoringTwo hk0 (Sum.inr ((decompStarEmb hk hi idx).mapEdgeSet
          ⟨s(w₁, w₂), he⟩))).val = j.val - 1 := by
      rw [hmap, starTotalColoringTwo_inr_val, starEdgePos_mk_swapZero]
    have hj_mem := mem_decompPosFinset_iff.mp (decompPosEquiv k hk i idx r).2
    have hj0 : j.val ≠ 0 := fun h ↦ hrz ((decompPosEquiv k hk i idx).injective (Subtype.ext (by
      rw [decompPosEquiv_zero hk hi idx]; exact Fin.ext (by simpa using h))))
    refine ⟨fun hcq ↦ hj_mem.1 (Fin.ext ?_), fun hci ↦ hj_mem.2 (Fin.ext ?_)⟩
    · have hv := congrArg Fin.val hcq; rw [hval] at hv; simp only [Fin.val_cast] at hv ⊢; omega
    · have hv := congrArg Fin.val hci; rw [hval] at hv; simp only [Fin.val_cast] at hv ⊢; omega

/-- Inherited `(2 * k - 3)`-total coloring on `starTranspositionGraph (k - 1) 2`. -/
def decompInheritedColoring {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    (starTranspositionGraph (k - 1) 2).totalGraph.Coloring (Fin (2 * k - 3)) :=
  Coloring.mk
    (fun x ↦ (decompColorEquiv k hk hi idx).symm
      ⟨starTotalColoringTwo (Nat.zero_lt_of_lt hk) (totalGraphEmb (decompStarEmb hk hi idx) x),
        decompStar_totalColoring_mem_colorFinset hk hi idx x⟩)
    (fun {x y} hadj hcol ↦ by
      have hadj' := (totalGraphEmb (decompStarEmb hk hi idx)).map_adj_iff.mpr hadj
      have hsub := congrArg (decompColorEquiv k hk hi idx) hcol
      simp only [OrderIso.apply_symm_apply] at hsub
      exact (starTotalColoringTwo (Nat.zero_lt_of_lt hk)).valid hadj' (congrArg Subtype.val hsub))

/-- `decompInheritedColoring` agrees with `starTotalColoringTwo` via `decompColorEquiv`. -/
theorem decompInheritedColoring_spec {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (x : MultisetPerm (k - 1) 2 ⊕ (starTranspositionGraph (k - 1) 2).edgeSet) :
    (decompColorEquiv k hk hi idx (decompInheritedColoring hk hi idx x)).1 =
      starTotalColoringTwo (Nat.zero_lt_of_lt hk)
        (totalGraphEmb (decompStarEmb hk hi idx) x) := by
  change ((decompColorEquiv k hk hi idx) ((decompColorEquiv k hk hi idx).symm _)).1 = _
  rw [OrderIso.apply_symm_apply]

private lemma swapZero_starTotalColoringTwo_eq {k : ℕ} (hk0 : 0 < k) (v : MultisetPerm k 2)
    {p₁ p₂ : Fin (k * 2)} {a₂ : Fin (2 * k)} (hp₂z : p₂ ≠ MultisetPerm.zeroFin hk0 two_pos)
    (hne : p₂ ≠ p₁) (hp₂a : p₂ = a₂.cast (Nat.mul_comm 2 k)) (ha₂0 : a₂.val ≠ 0)
    (hvp : v p₁ = v p₂) :
    starTotalColoringTwo hk0 (Sum.inl (v.swapZero hk0 two_pos p₁)) = ⟨a₂.val - 1, by omega⟩ := by
  have hsig : v.swapZero hk0 two_pos p₁ ∈ MultisetPerm.sigmaSet k hk0 a₂ := by
    rw [MultisetPerm.mem_sigmaSet_iff, ← hp₂a]
    change v.swapZero hk0 two_pos p₁ (MultisetPerm.zeroFin hk0 two_pos) =
      v.swapZero hk0 two_pos p₁ p₂
    rw [MultisetPerm.swapZero_apply_zeroFin,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v hp₂z hne]; exact hvp
  let col : Fin (2 * k - 1) := ⟨a₂.val - 1, by omega⟩
  change _ ∈ {x | starTotalColoringTwo hk0 (Sum.inl x) = col}
  rw [colorClass_starTotalColoringTwo_eq_sigmaSet,
    show (⟨col.val + 1, by omega⟩ : Fin (2 * k)) = a₂ from Fin.ext (by dsimp [col]; omega)]
  exact hsig

/-- For `1 < k`, `i ≠ 0`, and `idx`, `decompInheritedColoring hk hi idx` is efficient. -/
theorem isEfficientTotalColoring_decompInheritedColoring {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i) :
    IsEfficientTotalColoring (starTranspositionGraph (k - 1) 2)
      (decompInheritedColoring hk hi idx) := by
  have hk0 : 0 < k := by omega
  have hk1 : 0 < k - 1 := by omega
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hq0 : idx.2.1.val ≠ 0 := fun h ↦ idx.2.2.1 (Fin.ext h)
  have heff := isEfficientTotalColoring_starTotalColoringTwo hk0
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  let q' : Fin (k * 2) := idx.2.1.cast (Nat.mul_comm 2 k)
  have hi_z : i' ≠ MultisetPerm.zeroFin hk0 two_pos :=
    fun h ↦ hi (Fin.ext (by simpa [i'] using congrArg Fin.val h))
  have hq_z : q' ≠ MultisetPerm.zeroFin hk0 two_pos :=
    fun h ↦ idx.2.2.1 (Fin.ext (by simpa [q'] using congrArg Fin.val h))
  have hqi' : q' ≠ i' := fun h ↦ idx.2.2.2 (Fin.ext (by simpa [q', i'] using congrArg Fin.val h))
  intro w; let v := decompWord k hk i idx w
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun y _ ↦ ?_⟩
  · have hw_map : ∀ {u}, u ∈ (starTranspositionGraph (k - 1) 2).closedNeighborSet w →
        decompWord k hk i idx u ∈ (starTranspositionGraph k 2).closedNeighborSet v :=
      fun {u} hu ↦ by
      rcases ((starTranspositionGraph (k - 1) 2).mem_closedNeighborSet w u).mp hu with rfl | hadj
      · exact (starTranspositionGraph k 2).self_mem_closedNeighborSet _
      · exact ((starTranspositionGraph k 2).mem_closedNeighborSet _ _).mpr
          (Or.inr ((decompStarEmb hk hi idx).map_adj_iff.mpr hadj))
    dsimp only at heq
    have hcol : starTotalColoringTwo hk0 (Sum.inl (decompWord k hk i idx w₁)) =
        starTotalColoringTwo hk0 (Sum.inl (decompWord k hk i idx w₂)) := by
      rw [← decompStarEmb_apply hk hi idx w₁, ← decompStarEmb_apply hk hi idx w₂,
        ← totalGraphEmb_inl, ← totalGraphEmb_inl,
        ← decompInheritedColoring_spec hk hi idx (Sum.inl w₁),
        ← decompInheritedColoring_spec hk hi idx (Sum.inl w₂), heq]
    exact (decompStarEmb hk hi idx).injective ((heff v).injOn (hw_map hw₁) (hw_map hw₂) hcol)
  · let c := (decompColorEquiv k hk hi idx y).1
    have hcm := (decompColorEquiv k hk hi idx y).2
    simp only [decompColorFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hcm
    obtain ⟨v', hv'mem, hv'col⟩ := (heff v).surjOn (Set.mem_univ c)
    rcases ((starTranspositionGraph k 2).mem_closedNeighborSet v v').mp hv'mem with rfl | hadj
    · refine ⟨w, (starTranspositionGraph (k - 1) 2).self_mem_closedNeighborSet w, ?_⟩
      apply (decompColorEquiv k hk hi idx).injective; apply Subtype.ext
      rw [decompInheritedColoring_spec, totalGraphEmb_inl, decompStarEmb_apply]; exact hv'col
    · obtain ⟨j, _, hnej, rfl⟩ := (starTranspositionGraph_adj_iff hk0 two_pos).mp hadj
      have hji' : j ≠ i' := by
        rintro rfl; exact hcm.1 (hv'col.symm.trans (swapZero_starTotalColoringTwo_eq hk0 v hq_z hqi'
          rfl hq0 ((decompWord_apply_i k hk i idx w).trans
            (decompWord_apply_snd k hk i idx w).symm)))
      have hjq' : j ≠ q' := by
        rintro rfl; exact hcm.2 (hv'col.symm.trans (swapZero_starTotalColoringTwo_eq hk0 v hi_z
          hqi'.symm rfl hi0 ((decompWord_apply_snd k hk i idx w).trans
            (decompWord_apply_i k hk i idx w).symm)))
      let r : Fin ((k - 1) * 2) :=
        (decompPosEquiv k hk i idx).symm ⟨j, mem_decompPosFinset_iff.mpr ⟨hjq', hji'⟩⟩
      have her : (decompPosEquiv k hk i idx r).1 = j :=
        congrArg Subtype.val ((decompPosEquiv k hk i idx).apply_symm_apply _)
      have hne_w : w (MultisetPerm.zeroFin hk1 two_pos) ≠ w r := fun heqw ↦ hnej (by
        change v (MultisetPerm.zeroFin hk0 two_pos) = v j; rw [← her]
        change decompWord k hk i idx w (MultisetPerm.zeroFin hk0 two_pos) =
          decompWord k hk i idx w (decompPosEquiv k hk i idx r).1
        rw [decompWord_apply_zeroFin k hk hi idx w, decompWord_apply_decompPosEquiv, heqw])
      refine ⟨w.swapZero hk1 two_pos r,
        ((starTranspositionGraph (k - 1) 2).mem_closedNeighborSet _ _).mpr
          (Or.inr (starTranspositionGraph_adj_swapZero hk1 two_pos w hne_w)), ?_⟩
      apply (decompColorEquiv k hk hi idx).injective; apply Subtype.ext
      rw [decompInheritedColoring_spec, totalGraphEmb_inl, decompStarEmb_apply,
        decompWord_swapZero hk hi idx w r, her]; exact hv'col

/-- Counterexample at `k = 4` to Remark `\label{occur}`: `2 * 4 * (4 - 1) ≠ 4 * 2 ^ (4 - 1)`. -/
theorem not_occur_formula_four : 2 * 4 * (4 - 1) ≠ 4 * 2 ^ (4 - 1) := by decide

/-- For all `4 ≤ k`, `2 * k * (k - 1) < k * 2 ^ (k - 1)`. -/
theorem two_mul_mul_pred_lt_mul_pow : ∀ k : ℕ, 4 ≤ k → 2 * k * (k - 1) < k * 2 ^ (k - 1) := by
  intro k hk
  have hpow : ∀ n : ℕ, 3 ≤ n → 2 * n < 2 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have : 2 < 2 ^ m := lt_trans (by omega) ih
      calc 2 * (m + 1) = 2 * m + 2 := by ring
        _ < 2 ^ m + 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring
  calc 2 * k * (k - 1) = k * (2 * (k - 1)) := by ring
    _ < k * 2 ^ (k - 1) := Nat.mul_lt_mul_of_pos_left (hpow (k - 1) (by omega)) (by omega)

end ComponentDecomposition

/-! ### 4. Verification of Theorem `\label{app}` Conclusions for $ST_k^2$ ($2 < k$) -/

section TheoremApp

private lemma isRegularOfDegree_induce_congr {V : Type*} {G₁ G₂ : SimpleGraph V} {S T : Set V}
    [(G₁.induce S).LocallyFinite] [(G₂.induce T).LocallyFinite] {d : ℕ}
    (hG : G₁ = G₂) (hST : S = T) (h : (G₁.induce S).IsRegularOfDegree d) :
    (G₂.induce T).IsRegularOfDegree d := by
  subst hG; subst hST; intro v
  rw [← card_neighborSet_eq_degree, ← h v, ← card_neighborSet_eq_degree]
  exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

private lemma starTotalColoringTwo_classes_eq {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    let hk0 : 0 < k := by omega
    let a : Fin (2 * k - 1) := ⟨i.val - 1, by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega⟩
    (colorClass (starTranspositionGraph k 2) (starTotalColoringTwo hk0) a)ᶜ =
        (MultisetPerm.sigmaSet k hk0 i)ᶜ ∧
      (starTranspositionGraph k 2).deleteEdges
          (edgeColorClass (starTranspositionGraph k 2) (starTotalColoringTwo hk0) a) =
        (starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k hk0 i) := by
  have hk0 : 0 < k := by omega
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have ha : (⟨(⟨i.val - 1, by omega⟩ : Fin (2 * k - 1)).val + 1, by omega⟩ : Fin (2 * k)) = i :=
    Fin.ext (by dsimp; omega)
  exact ⟨by rw [colorClass_starTotalColoringTwo_eq hk0 _, ha],
    by rw [edgeColorClass_starTotalColoringTwo_eq hk0 _, ha]⟩

/-- Deleting `sigmaSet k hk i` from `starTranspositionGraph k 2` is `(2 * k - 3)`-regular. -/
theorem isRegularOfDegree_induce_compl_sigmaSet {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    ((starTranspositionGraph k 2).induce
      (MultisetPerm.sigmaSet k (by omega) i)ᶜ).IsRegularOfDegree (2 * k - 3) :=
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  isRegularOfDegree_induce_congr rfl (starTotalColoringTwo_classes_eq hk hi).1
    (isRegularOfDegree_induce_compl_colorClass (h := 2 * k) (by omega)
      (isEfficientTotalColoring_starTotalColoringTwo (by omega)) ⟨i.val - 1, by omega⟩)

/-- `edgeColorClass` at `i - 1` forms a perfect matching on `ST_k^2[(Σ_i^k)ᶜ]`. -/
theorem isPerfectMatching_sigmaEdgeColorClass {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    let hk0 : 0 < k := by omega
    let a : Fin (2 * k - 1) :=
      ⟨i.val - 1, by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega⟩
    (edgeColorClassSubgraph (starTranspositionGraph k 2)
      (starTotalColoringTwo hk0) a).IsPerfectMatching :=
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  isPerfectMatching_edgeColorClass (h := 2 * k) (by omega)
    (isEfficientTotalColoring_starTotalColoringTwo (by omega)) ⟨i.val - 1, by omega⟩

/-- Deleting `sigmaEdgeColorClass k _ i` from `starTranspositionGraph k 2` is biregular. -/
theorem isBiregular_deleteEdges_sigmaEdgeColorClass {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    ((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k (by omega) i)).IsBiregular := by
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have h := isBiregular_deleteEdges_edgeColorClass (h := 2 * k) (by omega)
    (isEfficientTotalColoring_starTotalColoringTwo (by omega)) ⟨i.val - 1, by omega⟩
  have ha : (⟨(⟨i.val - 1, by omega⟩ : Fin (2 * k - 1)).val + 1, by omega⟩ : Fin (2 * k)) = i :=
    Fin.ext (by dsimp; omega)
  convert h using 2; rw [edgeColorClass_starTotalColoringTwo_eq (by omega) _, ha]

/-- Deleting `sigmaSet k _ i` and `sigmaEdgeColorClass k _ i` gives a `(2 * k - 4)`-regular graph.
-/
theorem isRegularOfDegree_deleteEdges_induce_compl_sigmaSet {k : ℕ} (hk : 1 < k)
    {i : Fin (2 * k)} (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    (((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k (by omega) i)).induce
        (MultisetPerm.sigmaSet k (by omega) i)ᶜ).IsRegularOfDegree (2 * k - 4) :=
  have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hcl := starTotalColoringTwo_classes_eq hk hi
  isRegularOfDegree_induce_congr hcl.2 hcl.1
    (isRegularOfDegree_deleteEdges_induce_compl (h := 2 * k) (by omega)
      (isEfficientTotalColoring_starTotalColoringTwo (by omega)) ⟨i.val - 1, by omega⟩)

private lemma exists_perm_two_apply {α : Type*} {x₁ x₂ y₁ y₂ : α} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃ σ : Equiv.Perm α, σ y₁ = x₁ ∧ σ y₂ = x₂ := by
  classical
  let τ := Equiv.swap x₁ y₁
  refine ⟨τ * Equiv.swap y₂ (τ.symm x₂), ?_, by simp [τ]⟩
  have hne : τ.symm x₂ ≠ y₁ := fun h ↦ hx (by simpa [τ] using (congrArg τ h).symm)
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy hne.symm]; simp [τ]

private lemma reachable_within_decompEmb {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) (idx : DecompIdx k hk i)
    (w₁ w₂ : MultisetPerm (k - 1) 2) :
    ((starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k (by omega) i)ᶜ).Reachable
      (decompEmb hk hi idx w₁) (decompEmb hk hi idx w₂) := by
  obtain ⟨walk⟩ := (connected_starTranspositionGraph (by omega : 0 < k - 1) two_pos).preconnected
    w₁ w₂
  exact ⟨walk.map ⟨fun w ↦ decompEmb hk hi idx w,
    fun hadj ↦ (decompStarEmb hk hi idx).map_adj_iff.mpr hadj⟩⟩

private lemma reachable_decompEmb_hop {k : ℕ} (hk : 1 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩)
    {idx₁ idx₂ : DecompIdx k hk i} (hb : idx₁.1 ≠ idx₂.1) (hq : idx₁.2.1 ≠ idx₂.2.1)
    (w₁ w₂ : MultisetPerm (k - 1) 2) :
    ((starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k (by omega) i)ᶜ).Reachable
      (decompEmb hk hi idx₁ w₁) (decompEmb hk hi idx₂ w₂) := by
  have hk0 : 0 < k := by omega
  have hk1 : 0 < k - 1 := by omega
  let G' := (starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k hk0 i)ᶜ
  let z := MultisetPerm.zeroFin hk0 two_pos; let z' := MultisetPerm.zeroFin hk1 two_pos
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  let q₁' : Fin (k * 2) := idx₁.2.1.cast (Nat.mul_comm 2 k)
  let q₂' : Fin (k * 2) := idx₂.2.1.cast (Nat.mul_comm 2 k)
  have hq₂z : q₂' ≠ z := fun h ↦ idx₂.2.2.1 (Fin.ext (by simpa [q₂', z] using congrArg Fin.val h))
  have hq₂q₁ : q₂' ≠ q₁' :=
    fun h ↦ hq (Fin.ext (by simpa [q₁', q₂'] using (congrArg Fin.val h).symm))
  have hq₂i : q₂' ≠ i' :=
    fun h ↦ idx₂.2.2.2 (Fin.ext (by simpa [q₂', i'] using congrArg Fin.val h))
  let r₁ := (decompPosEquiv k hk i idx₁).symm ⟨q₂', mem_decompPosFinset_iff.mpr ⟨hq₂q₁, hq₂i⟩⟩
  have hr₁_eq : (decompPosEquiv k hk i idx₁ r₁).1 = q₂' :=
    congrArg Subtype.val ((decompPosEquiv k hk i idx₁).apply_symm_apply _)
  have hrz : z' ≠ r₁ := fun h ↦ hq₂z (by rw [← hr₁_eq, ← h, decompPosEquiv_zero hk hi idx₁])
  obtain ⟨a, ha⟩ := exists_castPredSucc_eq hk hb.symm
  have hp_ne : (finProdFinEquiv (a, 0) : Fin ((k - 1) * 2)) ≠ finProdFinEquiv (a, 1) := fun h ↦ by
    have h01 := congrArg Fin.val (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2; simp at h01
  obtain ⟨σ, hσ0, hσr⟩ := exists_perm_two_apply hp_ne hrz
  let w_mid : MultisetPerm (k - 1) 2 := (MultisetPerm.canonicalWord (k - 1) 2 two_pos).permAct σ
  have hw0 : w_mid z' = a := by
    change MultisetPerm.canonicalWord (k - 1) 2 two_pos (σ z') = a
    rw [hσ0, MultisetPerm.canonicalWord_finProdFinEquiv]
  have hwr : w_mid r₁ = a := by
    change MultisetPerm.canonicalWord (k - 1) 2 two_pos (σ r₁) = a
    rw [hσr, MultisetPerm.canonicalWord_finProdFinEquiv]
  let u := decompWord k hk i idx₁ w_mid
  have hu_z : u z = idx₂.1 := by rw [decompWord_apply_zeroFin k hk hi idx₁ w_mid, hw0, ha]
  have hu_q₂ : u q₂' = idx₂.1 := by rw [← hr₁_eq, decompWord_apply_decompPosEquiv, hwr, ha]
  have hu_i : u i' = idx₁.1 := decompWord_apply_i k hk i idx₁ w_mid
  let u' := u.swapZero hk0 two_pos i'
  have hu'_not : u' ∉ MultisetPerm.sigmaSet k hk0 i := by
    rw [MultisetPerm.mem_sigmaSet_iff]; change u' z ≠ u' i'
    rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self, hu_i, hu_z]; exact hb
  have hadj : G'.Adj (decompEmb hk hi idx₁ w_mid) ⟨u', hu'_not⟩ :=
    starTranspositionGraph_adj_swapZero hk0 two_pos u (by rw [hu_z, hu_i]; exact hb.symm)
  obtain ⟨w_dst, hw_dst⟩ := (mem_range_decompEmb_iff hk hi idx₂ ⟨u', hu'_not⟩).mpr
    ⟨by change u' i' = idx₂.1; rw [MultisetPerm.swapZero_apply_self, hu_z],
     by change u' q₂' = idx₂.1
        rw [MultisetPerm.swapZero_apply_of_ne hk0 two_pos u hq₂z hq₂i, hu_q₂]⟩
  exact (reachable_within_decompEmb hk hi idx₁ w₁ w_mid).trans
    ((hw_dst ▸ hadj.reachable : G'.Reachable (decompEmb hk hi idx₁ w_mid)
      (decompEmb hk hi idx₂ w_dst)).trans (reachable_within_decompEmb hk hi idx₂ w_dst w₂))

/-- For `2 < k` and `i ≠ 0`, `ST_k^2[(Σ_i^k)ᶜ]` is connected (Theorem `\label{app}`). -/
theorem connected_induce_compl_sigmaSet {k : ℕ} (hk : 2 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    ((starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k (by omega) i)ᶜ).Connected := by
  have hk1 : 1 < k := by omega
  let G' := (starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k (by omega) i)ᶜ
  let z0 : Fin (2 * k) := ⟨0, Nat.mul_pos two_pos (by omega)⟩
  let S : Finset (Fin (2 * k)) := Finset.univ.filter fun q ↦ q ≠ z0 ∧ q ≠ i
  have hScard : S.card = 2 * k - 2 := by
    rw [show S = (Finset.univ.erase z0).erase i by ext q; simp [S, Finset.mem_erase, and_comm],
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let idx₀ : DecompIdx k hk1 i := (⟨0, by omega⟩, ⟨q₀, (Finset.mem_filter.mp hq₀).2⟩)
  let w₀ := MultisetPerm.canonicalWord (k - 1) 2 two_pos
  refine (connected_iff_exists_forall_reachable G').mpr ⟨decompEmb hk1 hi idx₀ w₀, fun u ↦ ?_⟩
  obtain ⟨idx, w, rfl⟩ := Set.mem_iUnion.mp (by rw [iUnion_range_decompEmb hk1 hi]; trivial :
    u ∈ ⋃ idx : DecompIdx k hk1 i, Set.range (decompEmb hk1 hi idx))
  by_cases hne : idx₀.1 ≠ idx.1 ∧ idx₀.2.1 ≠ idx.2.1
  · exact reachable_decompEmb_hop hk1 hi hne.1 hne.2 w₀ w
  · by_cases hidx_eq : idx₀ = idx
    · subst hidx_eq; exact reachable_within_decompEmb hk1 hi idx₀ w₀ w
    · have hcc := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin k)).erase idx₀.1)
        (a := idx.1)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcc
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase idx₀.1).erase
        idx.1 : Finset (Fin k)).card)
      have hr1 := Finset.pred_card_le_card_erase (s := S) (a := idx₀.2.1)
      have hr2 := Finset.pred_card_le_card_erase (s := S.erase idx₀.2.1) (a := idx.2.1)
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase idx₀.2.1).erase idx.2.1).card)
      have hc₁ := Finset.mem_erase.mp hc; have hr₁ := Finset.mem_erase.mp hr
      have hr₂ := Finset.mem_erase.mp hr₁.2
      let r' : {q : Fin (2 * k) // q ≠ z0 ∧ q ≠ i} := ⟨r, (Finset.mem_filter.mp hr₂.2).2⟩
      exact (reachable_decompEmb_hop hk1 hi (Finset.mem_erase.mp hc₁.2).1.symm hr₂.1.symm
        w₀ w₀ (idx₂ := (c, r'))).trans (reachable_decompEmb_hop hk1 hi hc₁.1 hr₁.1 w₀ w
          (idx₁ := (c, r')) (idx₂ := idx))

/-- Concrete sharpness witness at `k = 2`: `(starTranspositionGraph 2 2).induce (sigmaSet 2 _ 1)ᶜ`
is disconnected. -/
theorem not_connected_induce_compl_sigmaSet_two :
    ¬ ((starTranspositionGraph 2 2).induce
      (MultisetPerm.sigmaSet 2 (by decide) ⟨1, by decide⟩)ᶜ).Connected := by
  let f := cycleSixToMultisetTwoTwo; let S := MultisetPerm.sigmaSet 2 (by decide) ⟨1, by decide⟩
  have hS : S = {f 0, f 3} := example19_sigma_and_edges_two_two.1
  have hinj : Function.Injective f := starTranspositionTwoTwoEquivCycleSix.injective
  have hf1 : f 1 ∉ S := by rw [hS]; simp [hinj.eq_iff]
  have hf4 : f 4 ∉ S := by rw [hS]; simp [hinj.eq_iff]
  intro hconn; obtain ⟨w⟩ := hconn.preconnected ⟨f 1, hf1⟩ ⟨f 4, hf4⟩
  let P : ↑Sᶜ → Prop := fun u ↦ u.1 = f 1 ∨ u.1 = f 2
  have hadj_pres : ∀ u v : ↑Sᶜ, ((starTranspositionGraph 2 2).induce Sᶜ).Adj u v →
      (P u ↔ P v) := fun u v huv ↦ by
    obtain ⟨a, ha⟩ := starTranspositionTwoTwoEquivCycleSix.surjective u.1
    obtain ⟨b, hb⟩ := starTranspositionTwoTwoEquivCycleSix.surjective v.1
    have hadj_c : (cycleGraph 6).Adj a b :=
      starTranspositionTwoTwoEquivCycleSix.map_rel_iff.mp (by rwa [ha, hb])
    have hnot : ∀ x (hx : f x ∈ Sᶜ), x ≠ 0 ∧ x ≠ 3 := fun x hx ↦ by
      rw [Set.mem_compl_iff, hS] at hx; simpa [hinj.eq_iff, not_or] using hx
    have ha_not := hnot a (by change f a = ↑u at ha; rw [ha]; exact u.2)
    have hb_not := hnot b (by change f b = ↑v at hb; rw [hb]; exact v.2)
    rw [SimpleGraph.cycleGraph_adj] at hadj_c
    have hfin : a = 1 ∨ a = 2 ↔ b = 1 ∨ b = 2 := by
      clear u v huv ha hb; revert a b hadj_c ha_not hb_not; decide
    have hPu : P u ↔ a = 1 ∨ a = 2 := by
      dsimp [P]; rw [← ha]; exact or_congr hinj.eq_iff hinj.eq_iff
    have hPv : P v ↔ b = 1 ∨ b = 2 := by
      dsimp [P]; rw [← hb]; exact or_congr hinj.eq_iff hinj.eq_iff
    exact hPu.trans (hfin.trans hPv.symm)
  have hwalk_pres : ∀ {u v : ↑Sᶜ}, ((starTranspositionGraph 2 2).induce Sᶜ).Walk u v →
      (P u ↔ P v) := fun {u v} walk ↦ by
    induction walk with
    | nil => exact Iff.rfl | cons hadj _ ih => exact (hadj_pres _ _ hadj).trans ih
  have hp4 : P ⟨f 4, hf4⟩ := (hwalk_pres w).mp (Or.inl rfl)
  simp only [P, hinj.eq_iff] at hp4; exact absurd hp4 (by decide)

private def sevenCycleBase {k : ℕ} (hk : 2 < k) (r : Fin 7) : MultisetPerm k 2 :=
  let hk0 : 0 < k := by omega
  let w₀ := MultisetPerm.canonicalWord k 2 two_pos
  let w₁ := w₀.swapZero hk0 two_pos ⟨2, by omega⟩
  let w₂ := w₁.swapZero hk0 two_pos ⟨1, by omega⟩
  let w₃ := w₂.swapZero hk0 two_pos ⟨4, by omega⟩
  let w₄ := w₃.swapZero hk0 two_pos ⟨2, by omega⟩
  let w₅ := w₄.swapZero hk0 two_pos ⟨1, by omega⟩
  let w₆ := w₅.swapZero hk0 two_pos ⟨2, by omega⟩
  match r with
  | ⟨0, _⟩ => w₀ | ⟨1, _⟩ => w₁ | ⟨2, _⟩ => w₂ | ⟨3, _⟩ => w₃
  | ⟨4, _⟩ => w₄ | ⟨5, _⟩ => w₅ | ⟨6, _⟩ => w₆

private lemma sevenCycleBase_eval {k : ℕ} (hk : 2 < k) (r : Fin 7) :
    let w := sevenCycleBase hk r
    (w ⟨0, by omega⟩).val = (![0, 1, 0, 2, 0, 1, 2] : Fin 7 → ℕ) r ∧
    (w ⟨1, by omega⟩).val = (![0, 0, 1, 1, 1, 0, 0] : Fin 7 → ℕ) r ∧
    (w ⟨2, by omega⟩).val = (![1, 0, 0, 0, 2, 2, 1] : Fin 7 → ℕ) r ∧
    (w ⟨4, by omega⟩).val = (![2, 2, 2, 0, 0, 0, 0] : Fin 7 → ℕ) r := by
  have hk0 : 0 < k := by omega
  let z := MultisetPerm.zeroFin hk0 two_pos
  let p₁ : Fin (k * 2) := ⟨1, by omega⟩; let p₂ : Fin (k * 2) := ⟨2, by omega⟩
  let p₄ : Fin (k * 2) := ⟨4, by omega⟩
  have hn : ∀ {a b : ℕ} (ha : a < k * 2) (hb : b < k * 2), a ≠ b →
      (⟨a, ha⟩ : Fin (k * 2)) ≠ ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val h)
  have h1z := hn (by omega) (by omega) (by omega : 1 ≠ 0)
  have h2z := hn (by omega) (by omega) (by omega : 2 ≠ 0)
  have h4z := hn (by omega) (by omega) (by omega : 4 ≠ 0)
  have h12 := hn (by omega) (by omega) (by omega : 1 ≠ 2)
  have h14 := hn (by omega) (by omega) (by omega : 1 ≠ 4)
  have h24 := hn (by omega) (by omega) (by omega : 2 ≠ 4)
  have sw₁ : ∀ v : MultisetPerm k 2,
      ((v.swapZero hk0 two_pos p₁) z).val = (v p₁).val ∧
      ((v.swapZero hk0 two_pos p₁) p₁).val = (v z).val ∧
      ((v.swapZero hk0 two_pos p₁) p₂).val = (v p₂).val ∧
      ((v.swapZero hk0 two_pos p₁) p₄).val = (v p₄).val := fun v ↦ by
    rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h2z h12.symm,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h4z h14.symm]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have sw₂ : ∀ v : MultisetPerm k 2,
      ((v.swapZero hk0 two_pos p₂) z).val = (v p₂).val ∧
      ((v.swapZero hk0 two_pos p₂) p₁).val = (v p₁).val ∧
      ((v.swapZero hk0 two_pos p₂) p₂).val = (v z).val ∧
      ((v.swapZero hk0 two_pos p₂) p₄).val = (v p₄).val := fun v ↦ by
    rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h1z h12,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h4z h24.symm]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have sw₄ : ∀ v : MultisetPerm k 2,
      ((v.swapZero hk0 two_pos p₄) z).val = (v p₄).val ∧
      ((v.swapZero hk0 two_pos p₄) p₁).val = (v p₁).val ∧
      ((v.swapZero hk0 two_pos p₄) p₂).val = (v p₂).val ∧
      ((v.swapZero hk0 two_pos p₄) p₄).val = (v z).val := fun v ↦ by
    rw [MultisetPerm.swapZero_apply_zeroFin, MultisetPerm.swapZero_apply_self,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h1z h14,
      MultisetPerm.swapZero_apply_of_ne hk0 two_pos v h2z h24]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have ew₀ : (sevenCycleBase hk 0 z).val = 0 ∧ (sevenCycleBase hk 0 p₁).val = 0 ∧
      (sevenCycleBase hk 0 p₂).val = 1 ∧ (sevenCycleBase hk 0 p₄).val = 2 := by
    simp [sevenCycleBase, z, p₁, p₂, p₄, MultisetPerm.canonicalWord_apply]
  have ew₁ : (sevenCycleBase hk 1 z).val = 1 ∧ (sevenCycleBase hk 1 p₁).val = 0 ∧
      (sevenCycleBase hk 1 p₂).val = 0 ∧ (sevenCycleBase hk 1 p₄).val = 2 := by
    have h := sw₂ (sevenCycleBase hk 0)
    change (sevenCycleBase hk 1 z).val = _ ∧ (sevenCycleBase hk 1 p₁).val = _ ∧
      (sevenCycleBase hk 1 p₂).val = _ ∧ (sevenCycleBase hk 1 p₄).val = _ at h
    rw [ew₀.1, ew₀.2.1, ew₀.2.2.1, ew₀.2.2.2] at h; exact h
  have ew₂ : (sevenCycleBase hk 2 z).val = 0 ∧ (sevenCycleBase hk 2 p₁).val = 1 ∧
      (sevenCycleBase hk 2 p₂).val = 0 ∧ (sevenCycleBase hk 2 p₄).val = 2 := by
    have h := sw₁ (sevenCycleBase hk 1)
    change (sevenCycleBase hk 2 z).val = _ ∧ (sevenCycleBase hk 2 p₁).val = _ ∧
      (sevenCycleBase hk 2 p₂).val = _ ∧ (sevenCycleBase hk 2 p₄).val = _ at h
    rw [ew₁.1, ew₁.2.1, ew₁.2.2.1, ew₁.2.2.2] at h; exact h
  have ew₃ : (sevenCycleBase hk 3 z).val = 2 ∧ (sevenCycleBase hk 3 p₁).val = 1 ∧
      (sevenCycleBase hk 3 p₂).val = 0 ∧ (sevenCycleBase hk 3 p₄).val = 0 := by
    have h := sw₄ (sevenCycleBase hk 2)
    change (sevenCycleBase hk 3 z).val = _ ∧ (sevenCycleBase hk 3 p₁).val = _ ∧
      (sevenCycleBase hk 3 p₂).val = _ ∧ (sevenCycleBase hk 3 p₄).val = _ at h
    rw [ew₂.1, ew₂.2.1, ew₂.2.2.1, ew₂.2.2.2] at h; exact h
  have ew₄ : (sevenCycleBase hk 4 z).val = 0 ∧ (sevenCycleBase hk 4 p₁).val = 1 ∧
      (sevenCycleBase hk 4 p₂).val = 2 ∧ (sevenCycleBase hk 4 p₄).val = 0 := by
    have h := sw₂ (sevenCycleBase hk 3)
    change (sevenCycleBase hk 4 z).val = _ ∧ (sevenCycleBase hk 4 p₁).val = _ ∧
      (sevenCycleBase hk 4 p₂).val = _ ∧ (sevenCycleBase hk 4 p₄).val = _ at h
    rw [ew₃.1, ew₃.2.1, ew₃.2.2.1, ew₃.2.2.2] at h; exact h
  have ew₅ : (sevenCycleBase hk 5 z).val = 1 ∧ (sevenCycleBase hk 5 p₁).val = 0 ∧
      (sevenCycleBase hk 5 p₂).val = 2 ∧ (sevenCycleBase hk 5 p₄).val = 0 := by
    have h := sw₁ (sevenCycleBase hk 4)
    change (sevenCycleBase hk 5 z).val = _ ∧ (sevenCycleBase hk 5 p₁).val = _ ∧
      (sevenCycleBase hk 5 p₂).val = _ ∧ (sevenCycleBase hk 5 p₄).val = _ at h
    rw [ew₄.1, ew₄.2.1, ew₄.2.2.1, ew₄.2.2.2] at h; exact h
  have ew₆ : (sevenCycleBase hk 6 z).val = 2 ∧ (sevenCycleBase hk 6 p₁).val = 0 ∧
      (sevenCycleBase hk 6 p₂).val = 1 ∧ (sevenCycleBase hk 6 p₄).val = 0 := by
    have h := sw₂ (sevenCycleBase hk 5)
    change (sevenCycleBase hk 6 z).val = _ ∧ (sevenCycleBase hk 6 p₁).val = _ ∧
      (sevenCycleBase hk 6 p₂).val = _ ∧ (sevenCycleBase hk 6 p₄).val = _ at h
    rw [ew₅.1, ew₅.2.1, ew₅.2.2.1, ew₅.2.2.2] at h; exact h
  rcases (by decide : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) r with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ew₀, ew₁, ew₂, ew₃, ew₄, ew₅, ew₆]

private lemma sevenCycleBase_adj {k : ℕ} (hk : 2 < k) (r : Fin 7) :
    let hk0 : 0 < k := by omega
    let p := (![2, 1, 4, 2, 1, 2, 4] : Fin 7 → ℕ) r
    have hp : p < k * 2 := by
      rcases (by decide : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) r
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [p] <;> omega
    sevenCycleBase hk (r + 1) = (sevenCycleBase hk r).swapZero hk0 two_pos ⟨p, hp⟩ ∧
      (sevenCycleBase hk r) (MultisetPerm.zeroFin hk0 two_pos) ≠
        (sevenCycleBase hk r) ⟨p, hp⟩ := by
  have hk0 : 0 < k := by omega
  have hz : MultisetPerm.zeroFin hk0 two_pos = ⟨0, by omega⟩ := rfl
  have ev := sevenCycleBase_eval hk
  have hr7 : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by decide
  refine ⟨?_, fun heq ↦ ?_⟩
  · rcases hr7 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, rfl, rfl, rfl, rfl, rfl, by
      change sevenCycleBase hk 0 = (sevenCycleBase hk 6).swapZero hk0 two_pos ⟨4, by omega⟩
      obtain ⟨z0, z1, z2, z4⟩ := ev 0; obtain ⟨e0, e1, e2, e4⟩ := ev 6
      refine MultisetPerm.ext fun m ↦ ?_
      by_cases hm : m = ⟨0, by omega⟩ ∨ m = ⟨1, by omega⟩ ∨ m = ⟨2, by omega⟩ ∨ m = ⟨4, by omega⟩
      · have hn : ∀ {a b : ℕ} (ha : a < k * 2) (hb : b < k * 2), a ≠ b →
            (⟨a, ha⟩ : Fin (k * 2)) ≠ ⟨b, hb⟩ := fun _ _ hab h ↦ hab (congrArg Fin.val h)
        rcases hm with rfl | rfl | rfl | rfl <;> refine Fin.ext ?_
        · rw [← hz, MultisetPerm.swapZero_apply_zeroFin, hz, z0, e4]; decide
        · rw [MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ (hn _ _ (by omega))
            (hn _ _ (by omega)), z1, e1]; decide
        · rw [MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ (hn _ _ (by omega))
            (hn _ _ (by omega)), z2, e2]; decide
        · rw [MultisetPerm.swapZero_apply_self, hz, z4, e0]; decide
      · push Not at hm
        have h0 : m ≠ MultisetPerm.zeroFin hk0 two_pos :=
          fun h ↦ hm.1 (Fin.ext (by simpa using congrArg Fin.val h))
        simp only [sevenCycleBase, MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ h0 hm.2.2.2,
          MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ h0 hm.2.2.1,
          MultisetPerm.swapZero_apply_of_ne hk0 two_pos _ h0 hm.2.1]]
  · have hv := congrArg Fin.val heq; rw [hz] at hv; obtain ⟨h0, h1, h2, h4⟩ := ev r
    rcases hr7 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp at hv h0 h1 h2 h4 <;> omega

/-- Explicit closed walk of length `7` in `ST_k^2 \ E_i^k` (`2 < k`, `i ≠ 0`). -/
def sevenCycleWalk_deleteEdges_sigmaEdgeColorClass {k : ℕ} (hk : 2 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    let G := (starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k (by omega) i)
    let v0 := (MultisetPerm.canonicalWord k 2 two_pos).permAct
      (Equiv.swap (⟨3, by omega⟩ : Fin (k * 2)) (i.cast (Nat.mul_comm 2 k)))
    G.Walk v0 v0 := by
  have hk0 : 0 < k := by omega
  let i' : Fin (k * 2) := i.cast (Nat.mul_comm 2 k)
  let σ : Equiv.Perm (Fin (k * 2)) := Equiv.swap ⟨3, by omega⟩ i'
  have hσ0 : σ (MultisetPerm.zeroFin hk0 two_pos) = MultisetPerm.zeroFin hk0 two_pos :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ by simp [Fin.ext_iff] at h)
      (fun h ↦ hi (Fin.ext (by simpa [i'] using (congrArg Fin.val h).symm)))
  let f : Fin 7 → MultisetPerm k 2 := fun r ↦ (sevenCycleBase hk r).permAct σ
  have hr7 : ∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by decide
  have hf_adj : ∀ r : Fin 7, ((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k hk0 i)).Adj (f r) (f (r + 1)) := by
    intro r; obtain ⟨heq, hne⟩ := sevenCycleBase_adj hk r
    let p : Fin (k * 2) := ⟨(![2, 1, 4, 2, 1, 2, 4] : Fin 7 → ℕ) r,
      by rcases hr7 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp <;> omega⟩
    have hp3 : p ≠ ⟨3, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; revert hv
      rcases hr7 r with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p]
    have hperm : ((sevenCycleBase hk r).swapZero hk0 two_pos p).permAct σ =
        (f r).swapZero hk0 two_pos (σ p) := MultisetPerm.ext fun m ↦ by
      simp only [f, MultisetPerm.permAct_apply, MultisetPerm.swapZero_apply]; congr 1
      by_cases hm0 : m = MultisetPerm.zeroFin hk0 two_pos
      · rw [hm0, hσ0, Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_self]
      · by_cases hmp : m = σ p
        · rw [hmp, Equiv.swap_apply_self, Equiv.swap_apply_right, Equiv.swap_apply_right, hσ0]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hm0 (σ.injective (h.trans hσ0.symm)))
            (fun h ↦ hmp (by have := congrArg σ h; simpa [σ] using this)),
            Equiv.swap_apply_of_ne_of_ne hm0 hmp]
    have hfr1 : f (r + 1) = (f r).swapZero hk0 two_pos (σ p) := by
      change (sevenCycleBase hk (r + 1)).permAct σ = _; rw [heq, hperm]
    have hne' : (f r) (MultisetPerm.zeroFin hk0 two_pos) ≠ (f r) (σ p) := by
      simpa [f, MultisetPerm.permAct_apply, hσ0, σ] using hne
    rw [deleteEdges_adj]
    refine ⟨hfr1 ▸ starTranspositionGraph_adj_swapZero hk0 two_pos (f r) hne', fun hmem ↦ ?_⟩
    rw [hfr1, mk'_mem_sigmaEdgeColorClass_iff hk0] at hmem
    have hid : σ p = σ ⟨3, by omega⟩ :=
      (starTranspositionGraph_unique_index hk0 two_pos hne' hmem.1 hmem.2).trans
        (by dsimp only [σ]; rw [Equiv.swap_apply_left])
    exact hp3 (σ.injective hid)
  exact Walk.cons (hf_adj 0) (Walk.cons (hf_adj 1) (Walk.cons (hf_adj 2)
    (Walk.cons (hf_adj 3) (Walk.cons (hf_adj 4) (Walk.cons (hf_adj 5)
      (Walk.cons (hf_adj 6) .nil))))))

/-- Length of `sevenCycleWalk_deleteEdges_sigmaEdgeColorClass` is `7`. -/
theorem length_sevenCycleWalk_deleteEdges_sigmaEdgeColorClass {k : ℕ} (hk : 2 < k)
    {i : Fin (2 * k)} (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    (sevenCycleWalk_deleteEdges_sigmaEdgeColorClass hk hi).length = 7 := by rfl

/-- For `2 < k` and `i ≠ 0`, `ST_k^2 \ E_i^k` is non-bipartite (Theorem `\label{app}`). -/
theorem not_isBipartite_deleteEdges_sigmaEdgeColorClass {k : ℕ} (hk : 2 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    ¬ ((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k (by omega) i)).IsBipartite := fun hbip ↦ by
  have heven := isBipartite_iff_forall_walk_even.mp hbip _
    (sevenCycleWalk_deleteEdges_sigmaEdgeColorClass hk hi)
  rw [length_sevenCycleWalk_deleteEdges_sigmaEdgeColorClass hk hi] at heven
  exact absurd heven (by decide)

/-- Odd girth upper bound `≤ 7` for `ST_k^2 \ E_i^k` (`2 < k`, `i ≠ 0`). -/
theorem oddGirth_deleteEdges_sigmaEdgeColorClass_le_seven {k : ℕ} (hk : 2 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    ((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k (by omega) i)).oddGirth ≤ 7 :=
  (Walk.oddGirth_le_length_of_odd (by
    rw [length_sevenCycleWalk_deleteEdges_sigmaEdgeColorClass]; decide)).trans_eq
    (length_sevenCycleWalk_deleteEdges_sigmaEdgeColorClass hk hi)

/-- Summary of Theorem `\label{app}` for `2 < k` and nonzero `i : Fin (2 * k)`. -/
theorem theorem_app_sigma {k : ℕ} (hk : 2 < k) {i : Fin (2 * k)}
    (hi : i ≠ ⟨0, Nat.mul_pos two_pos (by omega)⟩) :
    let hk0 : 0 < k := by omega
    let hk1 : 1 < k := by omega
    (starTranspositionGraph k 2).Connected ∧
    (starTranspositionGraph k 2).IsRegularOfDegree (2 * k - 2) ∧
    (3 : ℕ∞) < (starTranspositionGraph k 2).egirth ∧
    IsEfficientTotalColoring (starTranspositionGraph k 2) (starTotalColoringTwo hk0) ∧
    ((starTranspositionGraph k 2).induce (MultisetPerm.sigmaSet k hk0 i)ᶜ).Connected ∧
    ((starTranspositionGraph k 2).induce
      (MultisetPerm.sigmaSet k hk0 i)ᶜ).IsRegularOfDegree (2 * k - 3) ∧
    (((starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k hk0 i)).induce
      (MultisetPerm.sigmaSet k hk0 i)ᶜ).IsRegularOfDegree (2 * k - 4) ∧
    Fintype.card (DecompIdx k hk1 i) = 2 * k * (k - 1) ∧
    (∀ idx : DecompIdx k hk1 i,
      IsEfficientTotalColoring (starTranspositionGraph (k - 1) 2)
        (decompInheritedColoring hk1 hi idx)) ∧
    ((starTranspositionGraph k 2).deleteEdges (sigmaEdgeColorClass k hk0 i)).IsBiregular ∧
    ¬ ((starTranspositionGraph k 2).deleteEdges
      (sigmaEdgeColorClass k hk0 i)).IsBipartite :=
  ⟨connected_starTranspositionGraph (by omega) two_pos,
   isRegularOfDegree_starTranspositionTwo (by omega),
   three_lt_egirth_starTranspositionGraph k 2,
   isEfficientTotalColoring_starTotalColoringTwo (by omega),
   connected_induce_compl_sigmaSet hk hi,
   isRegularOfDegree_induce_compl_sigmaSet (by omega) hi,
   isRegularOfDegree_deleteEdges_induce_compl_sigmaSet (by omega) hi,
   card_decompIdx (by omega) hi,
   fun idx ↦ isEfficientTotalColoring_decompInheritedColoring (by omega) hi idx,
   isBiregular_deleteEdges_sigmaEdgeColorClass (by omega) hi,
   not_isBipartite_deleteEdges_sigmaEdgeColorClass hk hi⟩

end TheoremApp

end Papers.arxiv_2602_09965
