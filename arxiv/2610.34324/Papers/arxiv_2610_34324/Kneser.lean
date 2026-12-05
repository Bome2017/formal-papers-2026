module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2610_34324.OptimalFace

/-!
# Unique Rank-`(m - 1)` Optimal Max-Cut SDP Solutions on Kneser Graphs `K(m, 2)`

Formalization of Section 3 (`\label{sec:kneser}`, lines 207–286) of Bhardwaj and Narayanan
(`arXiv:2610.34324`), together with connectedness of `K(m, 2)` for `5 ≤ m`:

1. **Connectedness, canonical `Fin` indexing, and regularity**:
   `SimpleGraph.connected_kneserGraph_two` proves `K(V, 2)` is connected whenever
   `5 ≤ Fintype.card V`; `MaxCut.pairFinEquiv`, `MaxCut.kneserGraphFin`, and
   `MaxCut.kneserGraphFinIso` transport `SimpleGraph.kneserGraph (Fin m) 2` to
   `Fin (m.choose 2)`, proving connectedness (`5 ≤ m`) and `(m - 2).choose 2`-regularity.
2. **Incidence matrix and orthogonal subspace decomposition**:
   `MaxCut.kneserIncidence` (`N`), `MaxCut.kneserIncidence_transpose_mul_self`
   (`Nᵀ * N = (m - 2) I + J`), the zero-sum subspace `MaxCut.kneserOnePerp`, the image subspace
   `MaxCut.kneserTopSubspace` (`E`), and its orthogonal complement `MaxCut.kneserBotSubspace`
   (`(span {1} ⊔ E)ᗮ = ker Nᵀ`).
3. **Laplacian spectrum**:
   `MaxCut.kneserSpec` establishes the three eigenspaces of
   `L = (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian` (`0` on `span {1}`,
   `d + m - 3` on `E`, `d - 1` on `(span {1} ⊔ E)ᗮ`), positive semidefiniteness of
   `(d + m - 3) • 1 - L`, exact top eigenspace equality `= E`, and top eigenvalue
   `eigenvalues₀ ⟨0, _⟩ = d + m - 3`.
4. **Unique optimal correlation matrix and Barvinok–Pataki tightness**:
   `MaxCut.kneserOptMatrix` with entry `(m * |e ∩ f| - 4) / (2 * (m - 2))`, orthonormal basis
   parametrization via `kneserOnePerp`, spanning of `symMatrixSubmodule (m - 1)` via
   `MaxCut.symMatrixSubmodule_le_span_iff`, and `MaxCut.kneser_spec` proving uniqueness,
   rank `m - 1`, `optRank = rbp (m.choose 2)`, plus the isomorphism-invariant corollary
   `MaxCut.kneser_iso_spec`.
5. **Entrywise square and SDP value**:
   `MaxCut.kneserSqMatrix`, its unit-Gram representation `MaxCut.kneserSqMatrix_eq_gram_rowOuter`,
   linear expansion `MaxCut.kneserSqMatrix_eq_comb` in `1`, Johnson adjacency `B`, and Kneser
   adjacency `A`, three positive eigenvalues for `5 ≤ m`, the `m = 4` vanishing middle eigenvalue
   and `optRank = 1` witness `MaxCut.kneserGraphFin_four_optRank`, and the exact SDP value
   `MaxCut.sdpVal_kneserGraphFin`.

## Main declarations

* `SimpleGraph.connected_kneserGraph_two`, `SimpleGraph.isRegularOfDegree_kneserGraph_two`.
* `MaxCut.pairFinEquiv`, `MaxCut.kneserGraphFin`, `MaxCut.kneserGraphFinIso`,
  `MaxCut.kneserGraphFin_connected`, `MaxCut.kneserGraphFin_isRegularOfDegree`.
* `MaxCut.kneserIncidence`, `MaxCut.kneserIncidence_transpose_mul_self`,
  `MaxCut.kneserOnePerp`, `MaxCut.kneserTopSubspace`, `MaxCut.kneserBotSubspace`,
  `MaxCut.kneserBotSubspace_eq_ker`.
* `MaxCut.kneserSpec`.
* `MaxCut.kneserOptMatrix`, `MaxCut.kneserOptMatrix_mem_elliptope`,
  `MaxCut.kneserOptMatrix_rank`, `MaxCut.kneser_optFace_eq_singleton`,
  `MaxCut.kneser_spec`, `MaxCut.kneser_iso_spec`.
* `MaxCut.kneserSqMatrix`, `MaxCut.kneserSqMatrix_eq_gram_rowOuter`,
  `MaxCut.kneserSqMatrix_eq_comb`, `MaxCut.kneserSqMatrix_eigenvalues`,
  `MaxCut.kneserSqMatrix_posDef`, `MaxCut.kneserGraphFin_four_optRank`,
  `MaxCut.sdpVal_kneserGraphFin`.

## Source correspondence

Corresponds to `kneser.tex`, Section 3 (`\label{sec:kneser}`,
lines 207–286):
* Connectedness (used in Section 4, line 356): `SimpleGraph.connected_kneserGraph_two`,
  `MaxCut.kneserGraphFin_connected`.
* `\label{lem:kneserspec}`: `MaxCut.kneserSpec`.
* `\label{thm:kneser}`: `MaxCut.kneserOptMatrix`, `MaxCut.kneser_spec`, `MaxCut.kneser_iso_spec`.
* `\label{rem:square}`: `MaxCut.kneserSqMatrix`, `MaxCut.kneserSqMatrix_eq_gram_rowOuter`,
  `MaxCut.kneserSqMatrix_eq_comb`, `MaxCut.kneserSqMatrix_eigenvalues`,
  `MaxCut.kneserSqMatrix_posDef`, `MaxCut.kneserGraphFin_four_optRank`.
* `\label{rem:value}`: `MaxCut.sdpVal_kneserGraphFin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Connectedness and regularity of `K(V, 2)` -/

/-- The Kneser graph `kneserGraph V 2` is connected whenever `5 ≤ Fintype.card V`. -/
theorem connected_kneserGraph_two {V : Type*} [Fintype V] (hV : 5 ≤ Fintype.card V) :
    (kneserGraph V 2).Connected := by
  classical
  have h2 : 2 ≤ (Finset.univ : Finset V).card := by simpa using le_trans (by decide) hV
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_subset_card_eq h2
  let v₀ : {s : Finset V // s.card = 2} := ⟨u₀, hu₀⟩
  have hne : Nonempty {s : Finset V // s.card = 2} := ⟨v₀⟩
  rw [connected_iff_exists_forall_reachable]; refine ⟨v₀, fun w ↦ ?_⟩
  by_cases hdisj : Disjoint v₀.1 w.1
  · by_cases heq : v₀ = w
    · subst heq; exact Reachable.refl _
    · exact Adj.reachable ((kneserGraph_adj 2 v₀ w).mpr ⟨heq, hdisj⟩)
  · have hinter : 1 ≤ (v₀.1 ∩ w.1).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdisj)
    have hunion : (v₀.1 ∪ w.1).card ≤ 3 := by
      have hsum := Finset.card_union_add_card_inter v₀.1 w.1; rw [v₀.2, w.2] at hsum; omega
    have hcomp : 2 ≤ (Finset.univ \ (v₀.1 ∪ w.1)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    obtain ⟨z, hzsub, hzcard⟩ := Finset.exists_subset_card_eq hcomp
    let z' : {s : Finset V // s.card = 2} := ⟨z, hzcard⟩
    have hzdisj : ∀ a ∈ v₀.1 ∪ w.1, a ∉ z := fun a ha hza ↦
      (Finset.mem_sdiff.mp (hzsub hza)).2 ha
    exact ((kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2) v₀ z').mpr
      (Finset.disjoint_left.mpr fun a ha ↦ hzdisj a (Finset.mem_union_left _ ha))).reachable.trans
      ((kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2) z' w).mpr
        (Finset.disjoint_right.mpr fun a ha ↦ hzdisj a (Finset.mem_union_right _ ha))).reachable

/-- `kneserGraph V 2` is regular of degree `(Fintype.card V - 2).choose 2`. -/
theorem isRegularOfDegree_kneserGraph_two (V : Type*) [Fintype V] [DecidableEq V] :
    (kneserGraph V 2).IsRegularOfDegree ((Fintype.card V - 2).choose 2) := by
  intro e; rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hcard : (Finset.univ.filter ((kneserGraph V 2).Adj e)).card =
      ((Finset.univ \ e.1).powersetCard 2).card := by
    refine Finset.card_bij (fun f _ ↦ f.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro f hf
      have hadj := (kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2) e f).mp
        (Finset.mem_filter.mp hf).2
      exact Finset.mem_powersetCard.mpr ⟨fun a ha ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ a, Finset.disjoint_right.mp hadj ha⟩, f.2⟩
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      refine ⟨⟨s, hs.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2)]
      exact Finset.disjoint_right.mpr fun a ha ↦ (Finset.mem_sdiff.mp (hs.1 ha)).2
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, e.2]

end SimpleGraph

namespace MaxCut

open Matrix

noncomputable section

private lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]; rcases n with _ | k
  · simp
  · have hdvd : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(k + 1) * t, by subst ht; ring⟩
      · exact ⟨(t + 1) * k, by subst ht; ring⟩
    have hmulR : (((k + 1) * k / 2 : ℕ) : ℝ) * 2 = ((k : ℝ) + 1) * (k : ℝ) := by
      have h' : (((k + 1) * k / 2 : ℕ) : ℝ) * 2 = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      push_cast at h'; exact h'
    push_cast; linarith

private lemma real_sub_two_pos {m : ℕ} (hm : 3 ≤ m) : (0 : ℝ) < (m : ℝ) - 2 := by
  have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  by_contra hle
  exact hx (dotProduct_self_eq_zero.mp (le_antisymm (not_lt.mp hle)
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))

/-! ### 2. Canonical `Fin (m.choose 2)` model of `K(m, 2)` -/

/-- Canonical equivalence between the `2`-element subsets of `Fin m` and `Fin (m.choose 2)`. -/
def pairFinEquiv (m : ℕ) : {s : Finset (Fin m) // s.card = 2} ≃ Fin (m.choose 2) :=
  Fintype.equivFinOfCardEq (by rw [SimpleGraph.card_finset_card_eq, Fintype.card_fin])

/-- The Kneser graph `K(m, 2)` transported onto the canonical vertex type `Fin (m.choose 2)`. -/
def kneserGraphFin (m : ℕ) : SimpleGraph (Fin (m.choose 2)) where
  Adj i j := Disjoint ((pairFinEquiv m).symm i).1 ((pairFinEquiv m).symm j).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    have hc := ((pairFinEquiv m).symm i).2; rw [Disjoint.eq_bot_of_self h] at hc; simp at hc⟩

/-- Decidable adjacency instance for `MaxCut.kneserGraphFin`. -/
instance instDecidableRelKneserGraphFinAdj (m : ℕ) : DecidableRel (kneserGraphFin m).Adj :=
  Classical.decRel _

/-- Definitional equation for `MaxCut.kneserGraphFin`. -/
theorem kneserGraphFin_def (m : ℕ) :
    (kneserGraphFin m).Adj =
      fun i j ↦ Disjoint ((pairFinEquiv m).symm i).1 ((pairFinEquiv m).symm j).1 := rfl

@[simp, grind =]
theorem kneserGraphFin_adj (m : ℕ) (i j : Fin (m.choose 2)) :
    (kneserGraphFin m).Adj i j ↔
      Disjoint ((pairFinEquiv m).symm i).1 ((pairFinEquiv m).symm j).1 := Iff.rfl

@[grind =]
theorem kneserGraphFin_adj_pairFinEquiv (m : ℕ) (e f : {s : Finset (Fin m) // s.card = 2}) :
    (kneserGraphFin m).Adj (pairFinEquiv m e) (pairFinEquiv m f) ↔ Disjoint e.1 f.1 := by simp

/-- Graph isomorphism between `SimpleGraph.kneserGraph (Fin m) 2` and `MaxCut.kneserGraphFin m`. -/
def kneserGraphFinIso (m : ℕ) : SimpleGraph.kneserGraph (Fin m) 2 ≃g kneserGraphFin m where
  toEquiv := pairFinEquiv m
  map_rel_iff' {e f} := by
    rw [SimpleGraph.kneserGraph_adj_iff_disjoint (by decide : 1 ≤ 2)]
    exact kneserGraphFin_adj_pairFinEquiv m e f

@[simp, grind =]
theorem kneserGraphFinIso_apply (m : ℕ) (e : {s : Finset (Fin m) // s.card = 2}) :
    kneserGraphFinIso m e = pairFinEquiv m e := rfl

@[simp, grind =]
theorem kneserGraphFinIso_symm_apply (m : ℕ) (i : Fin (m.choose 2)) :
    (kneserGraphFinIso m).symm i = (pairFinEquiv m).symm i := rfl

/-- `MaxCut.kneserGraphFin m` is connected whenever `5 ≤ m`. -/
theorem kneserGraphFin_connected {m : ℕ} (hm : 5 ≤ m) : (kneserGraphFin m).Connected :=
  (kneserGraphFinIso m).connected_iff.mp
    (SimpleGraph.connected_kneserGraph_two (by simpa using hm))

/-- `MaxCut.kneserGraphFin m` is regular of degree `(m - 2).choose 2`. -/
theorem kneserGraphFin_isRegularOfDegree (m : ℕ) :
    (kneserGraphFin m).IsRegularOfDegree ((m - 2).choose 2) := by
  intro i
  have hdeg : (kneserGraphFin m).degree i =
      (SimpleGraph.kneserGraph (Fin m) 2).degree ((kneserGraphFinIso m).symm i) := by
    rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.neighborFinset_eq_filter]
    refine Finset.card_bij (fun j _ ↦ (kneserGraphFinIso m).symm j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (kneserGraphFinIso m).symm.map_rel_iff.mpr (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ (kneserGraphFinIso m).symm.injective h)
      (fun e he ↦ ⟨kneserGraphFinIso m e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (kneserGraphFinIso m).map_rel_iff.mpr (Finset.mem_filter.mp he).2⟩,
        (kneserGraphFinIso m).symm_apply_apply e⟩)
  rw [hdeg]; simpa using
    SimpleGraph.isRegularOfDegree_kneserGraph_two (Fin m) ((kneserGraphFinIso m).symm i)

/-! ### 3. Incidence matrix, `onePerp`, and orthogonal decomposition -/

/-- The vertex-edge (pair-versus-point) incidence matrix `N ∈ ℝ^{n × m}` of `K(m, 2)`. -/
def kneserIncidence (m : ℕ) : Matrix (Fin (m.choose 2)) (Fin m) ℝ :=
  Matrix.of fun i a ↦ if a ∈ ((pairFinEquiv m).symm i).1 then 1 else 0

/-- Definitional equation for `MaxCut.kneserIncidence`. -/
theorem kneserIncidence_def (m : ℕ) :
    kneserIncidence m =
      Matrix.of fun i a ↦ if a ∈ ((pairFinEquiv m).symm i).1 then (1 : ℝ) else 0 := rfl

@[simp, grind =]
theorem kneserIncidence_apply (m : ℕ) (i : Fin (m.choose 2)) (a : Fin m) :
    kneserIncidence m i a = if a ∈ ((pairFinEquiv m).symm i).1 then 1 else 0 := rfl

private lemma kneserIncidence_mulVec_pair {m : ℕ} (f : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    (kneserIncidence m *ᵥ f) (pairFinEquiv m ⟨{a, b}, Finset.card_pair hab⟩) = f a + f b := by
  simp only [Matrix.mulVec, dotProduct, kneserIncidence_apply, Equiv.symm_apply_apply]
  have hterm : ∀ x : Fin m, (if x ∈ ({a, b} : Finset (Fin m)) then (1 : ℝ) else 0) * f x =
      (if x = a then f a else 0) + (if x = b then f b else 0) := fun x ↦ by
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp [ha, hb, hab, hab.symm]
  simp_rw [hterm, Finset.sum_add_distrib]; simp

/-- `N *ᵥ 1 = 2 • 1` because every pair has two elements. -/
theorem kneserIncidence_mulVec_one (m : ℕ) :
    kneserIncidence m *ᵥ (1 : Fin m → ℝ) = (2 : ℝ) • (1 : Fin (m.choose 2) → ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct, ((pairFinEquiv m).symm i).2]

private lemma card_pair_mem_eq_sub_one {m : ℕ} (a : Fin m) :
    (Finset.univ.filter fun e : {s : Finset (Fin m) // s.card = 2} ↦ a ∈ e.1).card = m - 1 := by
  have hcard : (Finset.univ.erase a).card =
      (Finset.univ.filter fun e : {s : Finset (Fin m) // s.card = 2} ↦ a ∈ e.1).card := by
    refine Finset.card_bij
      (fun b hb ↦ ⟨{a, b}, Finset.card_pair (Finset.mem_erase.mp hb).1.symm⟩)
      (fun _ _ ↦ by simp) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun e he ↦ ?_)
    · have h1 := congrArg (fun e : {s : Finset (Fin m) // s.card = 2} ↦ e.1.erase a) h
      rw [Finset.erase_insert (by simp [(Finset.mem_erase.mp hb₁).1.symm]),
        Finset.erase_insert (by simp [(Finset.mem_erase.mp hb₂).1.symm])] at h1
      simpa using h1
    · have hae : a ∈ e.1 := (Finset.mem_filter.mp he).2
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hae, e.2] : (e.1.erase a).card = 1)
      have hba : b ≠ a := (Finset.mem_erase.mp (hb ▸ Finset.mem_singleton_self b)).1
      refine ⟨b, Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩, Subtype.ext ?_⟩
      have hx : insert a (e.1.erase a) = e.1 := Finset.insert_erase hae; rw [← hx, hb]
  rw [← hcard, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

/-- `Nᵀ *ᵥ 1 = (m - 1) • 1` because each point belongs to `m - 1` pairs. -/
theorem kneserIncidence_transpose_mulVec_one (m : ℕ) :
    (kneserIncidence m)ᵀ *ᵥ (1 : Fin (m.choose 2) → ℝ) = ((m : ℝ) - 1) • (1 : Fin m → ℝ) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kneserIncidence_apply,
    Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Equiv.sum_comp (pairFinEquiv m).symm (fun e ↦ if a ∈ e.1 then (1 : ℝ) else 0),
    Finset.sum_boole, card_pair_mem_eq_sub_one a, Nat.cast_sub a.pos]; simp

/-- Incidence identity `Nᵀ * N = (m - 2) • I + J`. -/
theorem kneserIncidence_transpose_mul_self (m : ℕ) :
    (kneserIncidence m)ᵀ * kneserIncidence m =
      ((m : ℝ) - 2) • (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext a b; by_cases hab : a = b
  · subst hab
    have hsum : ((kneserIncidence m)ᵀ * kneserIncidence m) a a =
        ∑ i : Fin (m.choose 2), kneserIncidence m i a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, kneserIncidence_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum]; simpa [Matrix.mulVec, dotProduct] using
      (congrFun (kneserIncidence_transpose_mulVec_one m) a).trans (by simp; ring)
  · have hpair : ∀ i : Fin (m.choose 2), kneserIncidence m i a * kneserIncidence m i b =
        if i = pairFinEquiv m ⟨{a, b}, Finset.card_pair hab⟩ then 1 else 0 := fun i ↦ by
      simp only [kneserIncidence_apply]
      by_cases hi : i = pairFinEquiv m ⟨{a, b}, Finset.card_pair hab⟩
      · subst hi; simp
      · have hne : (pairFinEquiv m).symm i ≠ ⟨{a, b}, Finset.card_pair hab⟩ :=
          fun h ↦ hi ((pairFinEquiv m).symm_apply_eq.mp h)
        by_cases ha : a ∈ ((pairFinEquiv m).symm i).1 <;>
          by_cases hb : b ∈ ((pairFinEquiv m).symm i).1
        · refine absurd (Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm) hne
          · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha
            · exact (Finset.mem_singleton.mp hx') ▸ hb
          · rw [((pairFinEquiv m).symm i).2, Finset.card_pair hab]
        · simp [hi, ha, hb]
        · simp [hi, ha]
        · simp [hi, ha]
    rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, hpair]; simp [hab]

/-- The zero-sum subspace `onePerp m = {f : Fin m → ℝ | ∑ a, f a = 0}`. -/
def kneserOnePerp (m : ℕ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {f | ∑ a : Fin m, f a = 0}
  add_mem' hf hg := by change ∑ a, _ = 0; simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib]; aesop
  zero_mem' := by simp
  smul_mem' c _ hf := by change ∑ a, c * _ = 0; rw [← Finset.mul_sum]; aesop

/-- Definitional equation for `MaxCut.kneserOnePerp`. -/
theorem kneserOnePerp_def (m : ℕ) :
    (kneserOnePerp m : Set (Fin m → ℝ)) = {f | ∑ a : Fin m, f a = 0} := rfl

@[simp, grind =]
theorem mem_kneserOnePerp_iff {m : ℕ} {f : Fin m → ℝ} :
    f ∈ kneserOnePerp m ↔ ∑ a : Fin m, f a = 0 := Iff.rfl

/-- The top Laplacian eigenspace candidate `E = {N *ᵥ f | f ∈ onePerp m}`. -/
def kneserTopSubspace (m : ℕ) : Submodule ℝ (Fin (m.choose 2) → ℝ) :=
  Submodule.map (Matrix.toLin' (kneserIncidence m)) (kneserOnePerp m)

/-- Definitional equation for `MaxCut.kneserTopSubspace`. -/
theorem kneserTopSubspace_def (m : ℕ) :
    kneserTopSubspace m = Submodule.map (Matrix.toLin' (kneserIncidence m)) (kneserOnePerp m) := rfl

@[simp, grind =]
theorem mem_kneserTopSubspace_iff {m : ℕ} {x : Fin (m.choose 2) → ℝ} :
    x ∈ kneserTopSubspace m ↔ ∃ f ∈ kneserOnePerp m, kneserIncidence m *ᵥ f = x := by
  simp [kneserTopSubspace_def]

/-- The orthogonal complement `(span ℝ {1} ⊔ E)ᗮ` in `Fin (m.choose 2) → ℝ` via the Euclidean
inner product on `EuclideanSpace ℝ (Fin (m.choose 2))`. -/
def kneserBotSubspace (m : ℕ) : Submodule ℝ (Fin (m.choose 2) → ℝ) :=
  Submodule.map (WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)).toLinearMap
    (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)).symm.toLinearMap
      (Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ⊔ kneserTopSubspace m))ᗮ

/-- Definitional equation for `MaxCut.kneserBotSubspace`. -/
theorem kneserBotSubspace_def (m : ℕ) :
    kneserBotSubspace m =
      Submodule.map (WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)).toLinearMap
        (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)).symm.toLinearMap
          (Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ⊔ kneserTopSubspace m))ᗮ := rfl

@[simp, grind =]
theorem mem_kneserBotSubspace_iff {m : ℕ} {x : Fin (m.choose 2) → ℝ} :
    x ∈ kneserBotSubspace m ↔
      ∀ y ∈ Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ⊔ kneserTopSubspace m,
        x ⬝ᵥ y = 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)
  rw [kneserBotSubspace_def, Submodule.mem_map]; constructor
  · rintro ⟨x', hx', rfl⟩ y hy
    have hzero := (Submodule.mem_orthogonal _ _).mp hx' (e.symm y) ⟨y, hy, rfl⟩
    change inner ℝ (e.symm y) x' = 0 at hzero
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hzero; simpa [e, star_trivial] using hzero
  · intro h
    refine ⟨e.symm x, (Submodule.mem_orthogonal _ _).mpr ?_, e.apply_symm_apply x⟩
    rintro _ ⟨y, hy, rfl⟩; change inner ℝ (e.symm y) (e.symm x) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [e, star_trivial] using h y hy

/-- For `1 ≤ m`, `span {1} ⊔ kneserTopSubspace m` equals the column space of `kneserIncidence m`. -/
theorem span_one_sup_kneserTopSubspace_eq_range {m : ℕ} (hm : 1 ≤ m) :
    Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ⊔ kneserTopSubspace m =
      LinearMap.range (Matrix.toLin' (kneserIncidence m)) := by
  refine le_antisymm (sup_le ?_ (by rintro _ ⟨f, _, rfl⟩; exact ⟨f, rfl⟩)) ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨(1 / 2 : ℝ) • (1 : Fin m → ℝ), by
      rw [Matrix.toLin'_apply, Matrix.mulVec_smul, kneserIncidence_mulVec_one, smul_smul]; norm_num⟩
  · rintro _ ⟨f, rfl⟩
    let c : ℝ := (∑ a : Fin m, f a) / (m : ℝ); let g : Fin m → ℝ := f - c • (1 : Fin m → ℝ)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg : g ∈ kneserOnePerp m := by
      rw [mem_kneserOnePerp_iff]
      simp only [g, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]; ring
    rw [Matrix.toLin'_apply, show f = c • (1 : Fin m → ℝ) + g from by simp [g], Matrix.mulVec_add,
      Matrix.mulVec_smul, kneserIncidence_mulVec_one, smul_smul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (mem_kneserTopSubspace_iff.mpr ⟨g, hg, rfl⟩))

/-- For `1 ≤ m`, `(span {1} ⊔ kneserTopSubspace m)ᗮ` equals `ker (Nᵀ)`. -/
theorem kneserBotSubspace_eq_ker {m : ℕ} (hm : 1 ≤ m) :
    kneserBotSubspace m = LinearMap.ker (kneserIncidence m)ᵀ.mulVecLin := by
  ext x; rw [mem_kneserBotSubspace_iff, span_one_sup_kneserTopSubspace_eq_range hm,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h ↦ dotProduct_self_eq_zero.mp ?_, fun h y ⟨f, hf⟩ ↦ ?_⟩
  · have h1 := h (kneserIncidence m *ᵥ ((kneserIncidence m)ᵀ *ᵥ x)) ⟨_, rfl⟩
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
  · rw [← hf, Matrix.toLin'_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      h, zero_dotProduct]

private lemma kneser_space_decomp {m : ℕ} (x : Fin (m.choose 2) → ℝ) :
    ∃ (c : ℝ) (y z : Fin (m.choose 2) → ℝ),
      y ∈ kneserTopSubspace m ∧ z ∈ kneserBotSubspace m ∧
      x = c • (1 : Fin (m.choose 2) → ℝ) + y + z ∧
      (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ y = 0 ∧
      (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ z = 0 ∧ y ⬝ᵥ z = 0 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (m.choose 2) → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m.choose 2))) :=
    Submodule.map e.symm.toLinearMap
      (Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ⊔ kneserTopSubspace m)
  have hWp : e.symm x - W.starProjection (e.symm x) ∈ Wᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
      rw [real_inner_comm]; exact W.starProjection_inner_eq_zero (e.symm x) u hu
  obtain ⟨w, hw, hwe⟩ := W.starProjection_apply_mem (e.symm x)
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  let z : Fin (m.choose 2) → ℝ := e (e.symm x - W.starProjection (e.symm x))
  have hz : z ∈ kneserBotSubspace m := by
    rw [kneserBotSubspace_def, Submodule.mem_map]; exact ⟨_, hWp, rfl⟩
  have hxz : x = c • (1 : Fin (m.choose 2) → ℝ) + y + z := by
    have hproj : e (W.starProjection (e.symm x)) = c • (1 : Fin (m.choose 2) → ℝ) + y := by
      rw [← hwe]; exact e.apply_symm_apply _
    have hz_eq : z = x - (c • (1 : Fin (m.choose 2) → ℝ) + y) := by
      dsimp only [z]; rw [map_sub, e.apply_symm_apply, hproj]
    rw [hz_eq]; abel
  have h1y : (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ y = 0 := by
    obtain ⟨f, hf, rfl⟩ := mem_kneserTopSubspace_iff.mp hy
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      kneserIncidence_transpose_mulVec_one, smul_dotProduct, one_dotProduct,
      mem_kneserOnePerp_iff.mp hf, smul_zero]
  have h1z : (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ z = 0 := by
    rw [dotProduct_comm]
    exact (mem_kneserBotSubspace_iff.mp hz) _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
  have hyz : y ⬝ᵥ z = 0 := by
    rw [dotProduct_comm]; exact (mem_kneserBotSubspace_iff.mp hz) _ (Submodule.mem_sup_right hy)
  exact ⟨c, y, z, hy, hz, hxz, h1y, h1z, hyz⟩

private lemma dotProduct_ortho_decomp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {x y z : Fin n → ℝ} {c a1 a2 a3 : ℝ}
    (hxz : x = c • (1 : Fin n → ℝ) + y + z)
    (h1y : (1 : Fin n → ℝ) ⬝ᵥ y = 0) (h1z : (1 : Fin n → ℝ) ⬝ᵥ z = 0) (hyz : y ⬝ᵥ z = 0)
    (hM1 : M *ᵥ (1 : Fin n → ℝ) = a1 • 1) (hMy : M *ᵥ y = a2 • y) (hMz : M *ᵥ z = a3 • z) :
    M *ᵥ x = (a1 * c) • (1 : Fin n → ℝ) + a2 • y + a3 • z ∧
    x ⬝ᵥ (M *ᵥ x) = a1 * (c ^ 2 * ((1 : Fin n → ℝ) ⬝ᵥ 1)) + a2 * (y ⬝ᵥ y) + a3 * (z ⬝ᵥ z) := by
  have hMx : M *ᵥ x = (a1 * c) • (1 : Fin n → ℝ) + a2 • y + a3 • z := by
    rw [hxz, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, hM1, hMy, hMz,
      smul_smul, mul_comm c a1]
  refine ⟨hMx, ?_⟩; rw [hMx, hxz]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    h1y, h1z, hyz, dotProduct_comm y (1 : Fin n → ℝ), dotProduct_comm z (1 : Fin n → ℝ),
    dotProduct_comm z y]; ring

/-! ### 4. Spectrum of the Kneser graph Laplacian -/

/-- The weighted Laplacian of `kneserGraphFin m` equals `((m - 2).choose 2) • 1 - A`. -/
theorem laplacian_kneserGraphFin_eq (m : ℕ) :
    (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian =
      (((m - 2).choose 2 : ℕ) : ℝ) •
        (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) -
        (kneserGraphFin m).adjMatrix ℝ := by
  have hdeg : ∀ i : Fin (m.choose 2), ∑ k : Fin (m.choose 2),
      (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).adj i k =
      (((m - 2).choose 2 : ℕ) : ℝ) := fun i ↦ by
    have hd := kneserGraphFin_isRegularOfDegree m i
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] at hd
    simp only [WeightedGraph.ofSimpleGraph_adj, Finset.sum_boole]; exact_mod_cast hd
  ext i j; by_cases hij : i = j
  · subst hij
    rw [WeightedGraph.laplacian_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdeg i]; simp
  · simp [WeightedGraph.laplacian_apply, hij, WeightedGraph.ofSimpleGraph_adj]

/-- `span {1}` lies in the `0`-eigenspace of the Kneser Laplacian. -/
theorem span_one_le_eigenspace_laplacian (m : ℕ) :
    Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ≤
      Module.End.eigenspace
        (Matrix.toLin' (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian) 0 := by
  rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_eigenspace_toLin'_iff]
  simp [WeightedGraph.laplacian_mulVec_one]

private lemma card_disjoint_pair_mem {m : ℕ} (hm : 3 ≤ m)
    (e : {s : Finset (Fin m) // s.card = 2}) (c : Fin m) :
    (∑ p : {s : Finset (Fin m) // s.card = 2},
        if Disjoint e.1 p.1 ∧ c ∈ p.1 then (1 : ℝ) else 0) =
      if c ∈ e.1 then 0 else ((m : ℝ) - 3) := by
  by_cases hc : c ∈ e.1
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h
      · exact absurd h.2 (Finset.disjoint_left.mp h.1 hc)
      · rfl
  · simp only [hc, ↓reduceIte, Finset.sum_boole]
    have hcard : (Finset.univ \ insert c e.1).card =
        (Finset.univ.filter fun p : {s : Finset (Fin m) // s.card = 2} ↦
          Disjoint e.1 p.1 ∧ c ∈ p.1).card := by
      refine Finset.card_bij (fun c' hc' ↦ ⟨{c, c'}, Finset.card_pair fun heq ↦
          (Finset.mem_sdiff.mp hc').2 (heq ▸ Finset.mem_insert_self c _)⟩) ?_ ?_ ?_
      · intro c' hc'; rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mpr fun x hx ↦ ?_,
          by simp⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hc
        · exact (Finset.mem_singleton.mp hx') ▸ hc'.2.2
      · intro c₁ hc₁ c₂ hc₂ h; rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc₁ hc₂
        have h1 : ({c, c₁} : Finset (Fin m)).erase c = ({c, c₂} : Finset (Fin m)).erase c :=
          congrArg (fun p : {s : Finset (Fin m) // s.card = 2} ↦ p.1.erase c) h
        rw [Finset.erase_insert (by simp [Ne.symm hc₁.2.1]),
          Finset.erase_insert (by simp [Ne.symm hc₂.2.1])] at h1
        simpa using h1
      · intro p hp; rw [Finset.mem_filter] at hp
        obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_erase_of_mem hp.2.2, p.2] : (p.1.erase c).card = 1)
        have hcmem : c' ∈ p.1.erase c := hc' ▸ Finset.mem_singleton_self c'
        have hcne : c' ≠ c := (Finset.mem_erase.mp hcmem).1
        have hce : c' ∉ e.1 := Finset.disjoint_right.mp hp.2.1 (Finset.mem_erase.mp hcmem).2
        refine ⟨c', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hcne, hce]⟩, Subtype.ext ?_⟩
        have hx : insert c (p.1.erase c) = p.1 := Finset.insert_erase hp.2.2; rw [← hx, hc']
    rw [← hcard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_insert_of_notMem hc, e.2, Nat.cast_sub hm]; simp

/-- On `kneserTopSubspace m` (for `3 ≤ m`), the adjacency matrix acts by `3 - m`. -/
theorem adjMatrix_kneserGraphFin_mulVec_of_mem_topSubspace {m : ℕ} (hm : 3 ≤ m)
    {x : Fin (m.choose 2) → ℝ} (hx : x ∈ kneserTopSubspace m) :
    (kneserGraphFin m).adjMatrix ℝ *ᵥ x = (3 - (m : ℝ)) • x := by
  obtain ⟨f, hf, rfl⟩ := mem_kneserTopSubspace_iff.mp hx; rw [mem_kneserOnePerp_iff] at hf
  ext i; let e := (pairFinEquiv m).symm i
  have hmul : ((kneserGraphFin m).adjMatrix ℝ *ᵥ (kneserIncidence m *ᵥ f)) i =
      ∑ p : {s : Finset (Fin m) // s.card = 2},
        (if Disjoint e.1 p.1 then (1 : ℝ) else 0) * ∑ c ∈ p.1, f c := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
    rw [← (pairFinEquiv m).sum_comp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinc : ∑ x : Fin m, kneserIncidence m (pairFinEquiv m p) x * f x = ∑ c ∈ p.1, f c := by
      simp [kneserIncidence_apply]
    by_cases hd : Disjoint e.1 p.1
    · have hadj : (kneserGraphFin m).Adj i (pairFinEquiv m p) := by simpa [e] using hd
      simp only [hadj, hd, ↓reduceIte, one_mul]; rw [hinc]
    · have hnd : ¬ (kneserGraphFin m).Adj i (pairFinEquiv m p) := by simpa [e] using hd
      simp only [hnd, hd, ↓reduceIte, zero_mul]
  have hswap : (∑ p : {s : Finset (Fin m) // s.card = 2},
        (if Disjoint e.1 p.1 then (1 : ℝ) else 0) * ∑ c ∈ p.1, f c) =
      ∑ c : Fin m, (∑ p : {s : Finset (Fin m) // s.card = 2},
        if Disjoint e.1 p.1 ∧ c ∈ p.1 then (1 : ℝ) else 0) * f c := by
    have hinner : ∀ p : {s : Finset (Fin m) // s.card = 2},
        (if Disjoint e.1 p.1 then (1 : ℝ) else 0) * (∑ c ∈ p.1, f c) =
          ∑ c : Fin m, (if Disjoint e.1 p.1 ∧ c ∈ p.1 then (1 : ℝ) else 0) * f c := fun p ↦ by
      by_cases hd : Disjoint e.1 p.1 <;> simp [hd]
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hmul, hswap]; simp_rw [card_disjoint_pair_mem hm e]
  have hsum_compl : ∑ c : Fin m, (if c ∈ e.1 then (0 : ℝ) else (m : ℝ) - 3) * f c =
      ((m : ℝ) - 3) * ∑ c ∈ Finset.univ \ e.1, f c := by
    have hsplit := (Finset.sum_sdiff (Finset.subset_univ e.1)
      (f := fun c ↦ (if c ∈ e.1 then (0 : ℝ) else (m : ℝ) - 3) * f c)).symm
    have hzero : ∑ c ∈ e.1, (if c ∈ e.1 then (0 : ℝ) else (m : ℝ) - 3) * f c = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by simp [hc]
    have hrem : ∑ c ∈ Finset.univ \ e.1, (if c ∈ e.1 then (0 : ℝ) else (m : ℝ) - 3) * f c =
        ∑ c ∈ Finset.univ \ e.1, ((m : ℝ) - 3) * f c :=
      Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_sdiff.mp hc).2]
    rw [hsplit, hzero, add_zero, hrem, Finset.mul_sum]
  have hsum_e : ∑ c ∈ Finset.univ \ e.1, f c = - ∑ c ∈ e.1, f c := by
    linarith [Finset.sum_sdiff (Finset.subset_univ e.1) (f := f)]
  have hxe : (kneserIncidence m *ᵥ f) i = ∑ c ∈ e.1, f c := by simp [Matrix.mulVec, dotProduct, e]
  rw [hsum_compl, hsum_e, ← hxe]; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `kneserTopSubspace m` lies in the `(((m - 2).choose 2 : ℝ) + m - 3)`-eigenspace of `L`. -/
theorem kneserTopSubspace_le_eigenspace_laplacian {m : ℕ} (hm : 3 ≤ m) :
    kneserTopSubspace m ≤
      Module.End.eigenspace
        (Matrix.toLin' (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian)
        (((m - 2).choose 2 : ℕ) + (m : ℝ) - 3) := by
  intro x hx
  rw [mem_eigenspace_toLin'_iff, laplacian_kneserGraphFin_eq, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, adjMatrix_kneserGraphFin_mulVec_of_mem_topSubspace hm hx]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- On `ker (Nᵀ)`, the adjacency matrix acts as the identity. -/
theorem adjMatrix_kneserGraphFin_mulVec_of_mem_ker {m : ℕ} {x : Fin (m.choose 2) → ℝ}
    (hx : x ∈ LinearMap.ker (kneserIncidence m)ᵀ.mulVecLin) :
    (kneserGraphFin m).adjMatrix ℝ *ᵥ x = x := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hsum_x : ∑ j : Fin (m.choose 2), x j = 0 := by
    have hdot : (2 : ℝ) • (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ x = 0 := by
      rw [← kneserIncidence_mulVec_one, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hx, zero_dotProduct]
    linarith [show (2 : ℝ) * ∑ j : Fin (m.choose 2), x j = 0 by
      simpa [smul_dotProduct, one_dotProduct] using hdot]
  have hrow_sum : ∀ a : Fin m, ∑ p : {s : Finset (Fin m) // s.card = 2},
      (if a ∈ p.1 then x (pairFinEquiv m p) else 0) = 0 := fun a ↦ by
    have ha := congrFun hx a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kneserIncidence_apply,
      Pi.zero_apply] at ha
    rw [← (pairFinEquiv m).sum_comp] at ha; simpa [Equiv.symm_apply_apply] using ha
  ext i; let e := (pairFinEquiv m).symm i
  obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp e.2
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  rw [← (pairFinEquiv m).sum_comp]
  have hterm : ∀ p : {s : Finset (Fin m) // s.card = 2},
      (if (kneserGraphFin m).Adj i (pairFinEquiv m p) then (1 : ℝ) else 0) *
          x (pairFinEquiv m p) =
        x (pairFinEquiv m p) - (if a ∈ p.1 then x (pairFinEquiv m p) else 0) -
          (if b ∈ p.1 then x (pairFinEquiv m p) else 0) +
          (if p = e then x (pairFinEquiv m p) else 0) := fun p ↦ by
    by_cases hd : Disjoint e.1 p.1
    · have hadj : (kneserGraphFin m).Adj i (pairFinEquiv m p) := by simpa [e] using hd
      have ha : a ∉ p.1 := Finset.disjoint_left.mp hd (by rw [heab]; simp)
      have hb : b ∉ p.1 := Finset.disjoint_left.mp hd (by rw [heab]; simp)
      have hpe : p ≠ e := fun h ↦ by
        have hd' : Disjoint e.1 e.1 := h ▸ hd
        have hc := e.2; rw [Disjoint.eq_bot_of_self hd'] at hc; simp at hc
      simp only [hadj, ha, hb, hpe, ↓reduceIte, one_mul, sub_zero, add_zero]
    · have hnd : ¬ (kneserGraphFin m).Adj i (pairFinEquiv m p) := by simpa [e] using hd
      have hae : a ∈ e.1 := by rw [heab]; simp
      have hbe : b ∈ e.1 := by rw [heab]; simp
      simp only [hnd, ↓reduceIte, zero_mul]
      by_cases ha : a ∈ p.1 <;> by_cases hb : b ∈ p.1
      · have hpe : p = e := Subtype.ext (Finset.eq_of_subset_of_card_le (by
            rw [heab]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact ha
            · exact (Finset.mem_singleton.mp ht') ▸ hb)
          (by rw [heab, p.2, Finset.card_pair hab])).symm
        subst hpe; simp only [hae, hbe, ↓reduceIte]; ring
      · have hpe : p ≠ e := fun h ↦ hb (h ▸ hbe); simp only [ha, hb, hpe, ↓reduceIte]; ring
      · have hpe : p ≠ e := fun h ↦ ha (h ▸ hae); simp only [ha, hb, hpe, ↓reduceIte]; ring
      · exfalso; apply hd; refine Finset.disjoint_left.mpr fun t ht ↦ ?_
        rw [heab] at ht; rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact ha
        · exact (Finset.mem_singleton.mp ht') ▸ hb
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum1 : ∑ p : {s : Finset (Fin m) // s.card = 2}, x (pairFinEquiv m p) = 0 := by
    rw [(pairFinEquiv m).sum_comp x]; exact hsum_x
  rw [hsum1, hrow_sum a, hrow_sum b]; simp [e]

/-- `ker Nᵀ` lies in the `((m - 2).choose 2 : ℝ) - 1` eigenspace of `L`. -/
theorem ker_transpose_le_eigenspace_laplacian (m : ℕ) :
    LinearMap.ker (kneserIncidence m)ᵀ.mulVecLin ≤
      Module.End.eigenspace
        (Matrix.toLin' (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian)
        ((((m - 2).choose 2 : ℕ) : ℝ) - 1) := by
  intro x hx
  rw [mem_eigenspace_toLin'_iff, laplacian_kneserGraphFin_eq, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, adjMatrix_kneserGraphFin_mulVec_of_mem_ker hx]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `(lam • 1 - L).PosSemidef` for `3 ≤ m`, where `lam = (m - 2).choose 2 + m - 3`. -/
theorem posSemidef_kneser_topEig_sub_laplacian {m : ℕ} (hm : 3 ≤ m) :
    (((((m - 2).choose 2 : ℕ) : ℝ) + (m : ℝ) - 3) •
        (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) -
        (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).laplacian).PosSemidef := by
  let G := WeightedGraph.ofSimpleGraph (kneserGraphFin m); let L := G.laplacian
  let lam : ℝ := (((m - 2).choose 2 : ℕ) : ℝ) + (m : ℝ) - 3
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul lam).sub G.laplacian_isSymm))
    fun x ↦ ?_
  obtain ⟨c, y, z, hy, hz, hxz, h1y, h1z, hyz⟩ := kneser_space_decomp x
  have hM1 : (lam • (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) - L) *ᵥ 1 = lam • 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, G.laplacian_mulVec_one, sub_zero]
  have hMy : (lam • (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) - L) *ᵥ y =
      (0 : ℝ) • y := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mem_eigenspace_toLin'_iff.mp (kneserTopSubspace_le_eigenspace_laplacian hm hy), sub_self,
      zero_smul]
  have hMz : (lam • (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) - L) *ᵥ z =
      ((m : ℝ) - 2) • z := by
    rw [kneserBotSubspace_eq_ker (by omega)] at hz
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      mem_eigenspace_toLin'_iff.mp (ker_transpose_le_eigenspace_laplacian m hz), ← sub_smul]
    congr 1; dsimp [lam]; ring
  rw [star_trivial, (dotProduct_ortho_decomp hxz h1y h1z hyz hM1 hMy hMz).2, zero_mul, add_zero]
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_nn : 0 ≤ (m : ℝ) - 2 := (real_sub_two_pos hm).le
  have hlam_nn : 0 ≤ lam := by
    have hdeg : (0 : ℝ) ≤ ((m - 2).choose 2 : ℕ) := Nat.cast_nonneg _; linarith
  have h11 : 0 ≤ (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ 1 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  positivity

/-- **Kneser Laplacian spectrum**: for `5 ≤ m`, `kneserGraphFin m` is
`(m - 2).choose 2`-regular, and its Laplacian `L` has eigenvalue `0` on `span {1}`,
`d + m - 3` on `E = kneserTopSubspace m`, `d - 1` on `(span {1} ⊔ E)ᗮ = ker Nᵀ`,
`(d + m - 3) • 1 - L` positive semidefinite, exact top eigenspace `= E`, and top eigenvalue
`eigenvalues₀ ⟨0, _⟩ = d + m - 3`. -/
theorem kneserSpec {m : ℕ} (hm : 5 ≤ m) :
    let G := WeightedGraph.ofSimpleGraph (kneserGraphFin m)
    let L := G.laplacian
    let lam : ℝ := (((m - 2).choose 2 : ℕ) : ℝ) + (m : ℝ) - 3
    let hn : 1 ≤ m.choose 2 := by
      rw [Nat.choose_two_right]; have hm4 : 4 ≤ m - 1 := by omega
      exact Nat.div_pos (by nlinarith) (by decide)
    (kneserGraphFin m).IsRegularOfDegree ((m - 2).choose 2) ∧
    (Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ≤
      Module.End.eigenspace (Matrix.toLin' L) 0) ∧
    (kneserTopSubspace m ≤ Module.End.eigenspace (Matrix.toLin' L) lam) ∧
    (kneserBotSubspace m = LinearMap.ker (kneserIncidence m)ᵀ.mulVecLin) ∧
    (kneserBotSubspace m ≤
      Module.End.eigenspace (Matrix.toLin' L) ((((m - 2).choose 2 : ℕ) : ℝ) - 1)) ∧
    (lam • (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) - L).PosSemidef ∧
    (Module.End.eigenspace (Matrix.toLin' L) lam = kneserTopSubspace m) ∧
    (G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ = lam) := by
  intro G L lam hn
  have hreg := kneserGraphFin_isRegularOfDegree m
  have h0 := span_one_le_eigenspace_laplacian m
  have hE := kneserTopSubspace_le_eigenspace_laplacian (by omega : 3 ≤ m)
  have hbot_ker := kneserBotSubspace_eq_ker (by omega : 1 ≤ m)
  have hbot : kneserBotSubspace m ≤
      Module.End.eigenspace (Matrix.toLin' L) ((((m - 2).choose 2 : ℕ) : ℝ) - 1) := by
    rw [hbot_ker]; exact ker_transpose_le_eigenspace_laplacian m
  have hpsd := posSemidef_kneser_topEig_sub_laplacian (by omega : 3 ≤ m)
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := real_sub_two_pos (by omega)
  have hlam_pos : 0 < lam := by
    have hdeg : (0 : ℝ) ≤ ((m - 2).choose 2 : ℕ) := Nat.cast_nonneg _; dsimp [lam]; linarith
  have heig_eq : Module.End.eigenspace (Matrix.toLin' L) lam = kneserTopSubspace m := by
    refine le_antisymm ?_ hE; intro x hx; rw [mem_eigenspace_toLin'_iff] at hx
    obtain ⟨c, y, z, hy, hz, hxz, h1y, h1z, hyz⟩ := kneser_space_decomp x
    have hL1 : L *ᵥ (1 : Fin (m.choose 2) → ℝ) = (0 : ℝ) • 1 :=
      G.laplacian_mulVec_one.trans (zero_smul _ _).symm
    have hdiff : (lam * c) • (1 : Fin (m.choose 2) → ℝ) + ((m : ℝ) - 2) • z = 0 := by
      have h0' : lam • x - L *ᵥ x = 0 := by rw [hx, sub_self]
      rw [← h0', (dotProduct_ortho_decomp hxz h1y h1z hyz hL1
        (mem_eigenspace_toLin'_iff.mp (hE hy)) (mem_eigenspace_toLin'_iff.mp (hbot hz))).1, hxz]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]; ring
    have hc0 : c = 0 := by
      have hdot1 : (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ
          ((lam * c) • (1 : Fin (m.choose 2) → ℝ) + ((m : ℝ) - 2) • z) = 0 := by
        rw [hdiff, dotProduct_zero]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h1z, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero] at hdot1
      have h11 : (0 : ℝ) < (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ 1 := by
        simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; positivity
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hdot1).resolve_right h11.ne')).resolve_left
        hlam_pos.ne'
    have hz0 : z = 0 := by
      rw [hc0, mul_zero, zero_smul, zero_add] at hdiff
      have hdotz : z ⬝ᵥ (((m : ℝ) - 2) • z) = 0 := by rw [hdiff, dotProduct_zero]
      rw [dotProduct_smul, smul_eq_mul] at hdotz
      exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hdotz).resolve_left hm2_pos.ne')
    rw [hc0, zero_smul, zero_add, hz0, add_zero] at hxz; rwa [hxz]
  have htop_eig :
      G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ = lam := by
    let lam_top := G.laplacian_isHermitian.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hn⟩
    let i₀ : Fin (m.choose 2) :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m.choose 2))))
        ⟨0, by rw [Fintype.card_fin]; exact hn⟩
    let v₀ : Fin (m.choose 2) → ℝ := ⇑(G.laplacian_isHermitian.eigenvectorBasis i₀)
    have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
      have hsq := congrArg (· ^ 2) (G.laplacian_isHermitian.eigenvectorBasis.orthonormal.1 i₀)
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simpa [v₀, dotProduct, sq] using hsq
    have hv₀_eig : L *ᵥ v₀ = lam_top • v₀ := by
      have heig : G.laplacian_isHermitian.eigenvalues i₀ = lam_top := by
        simp [Matrix.IsHermitian.eigenvalues, i₀, lam_top]
      simpa [v₀, heig, L] using G.laplacian_isHermitian.mulVec_eigenvectorBasis i₀
    have hle₁ : lam_top ≤ lam := by
      have hnn := hpsd.dotProduct_mulVec_nonneg v₀
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv₀_eig,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv₀_norm] at hnn
      linarith
    have hle₂ : lam ≤ lam_top := by
      let f₀ : Fin (m.choose 2) → ℝ := kneserIncidence m *ᵥ
        (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ) - Pi.single (⟨1, by omega⟩ : Fin m) 1)
      have hf₀_mem : f₀ ∈ kneserTopSubspace m := mem_kneserTopSubspace_iff.mpr ⟨_, by
        rw [mem_kneserOnePerp_iff]; simp [Finset.sum_sub_distrib], rfl⟩
      have hf₀_ne : f₀ ≠ 0 := fun h0' ↦ by
        have h02 : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
        have hval := congrFun h0' (pairFinEquiv m ⟨{⟨0, by omega⟩, ⟨2, by omega⟩},
          Finset.card_pair h02⟩)
        dsimp only [f₀] at hval; rw [kneserIncidence_mulVec_pair _ h02] at hval
        simp [Fin.ext_iff] at hval
      have hf₀_pos : 0 < f₀ ⬝ᵥ f₀ := dotProduct_self_pos_of_ne_zero hf₀_ne
      have hnn := (G.posSemidef_topEig_smul_one_sub_laplacian hn).dotProduct_mulVec_nonneg f₀
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        mem_eigenspace_toLin'_iff.mp (hE hf₀_mem), dotProduct_sub, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnn
      nlinarith
    exact le_antisymm hle₁ hle₂
  exact ⟨hreg, h0, hE, hbot_ker, hbot, hpsd, heig_eq, htop_eig⟩

/-! ### 5. Unique optimal correlation matrix for `K(m, 2)` -/

/-- The optimal correlation matrix `X*` for `K(m, 2)`, with entry
`(m * |e ∩ f| - 4) / (2 * (m - 2))`. -/
def kneserOptMatrix (m : ℕ) : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ :=
  Matrix.of fun i j ↦
    ((m : ℝ) * (((((pairFinEquiv m).symm i).1 ∩ ((pairFinEquiv m).symm j).1).card : ℕ) : ℝ) -
        4) /
      (2 * ((m : ℝ) - 2))

/-- Definitional equation for `MaxCut.kneserOptMatrix`. -/
theorem kneserOptMatrix_def (m : ℕ) :
    kneserOptMatrix m = Matrix.of fun i j ↦
      ((m : ℝ) * (((((pairFinEquiv m).symm i).1 ∩ ((pairFinEquiv m).symm j).1).card : ℕ) : ℝ) -
          4) /
        (2 * ((m : ℝ) - 2)) := rfl

@[simp, grind =]
theorem kneserOptMatrix_apply (m : ℕ) (i j : Fin (m.choose 2)) :
    kneserOptMatrix m i j =
      ((m : ℝ) *
          (((((pairFinEquiv m).symm i).1 ∩ ((pairFinEquiv m).symm j).1).card : ℕ) : ℝ) -
          4) /
        (2 * ((m : ℝ) - 2)) := rfl

/-- For `3 ≤ m`, every diagonal entry of `MaxCut.kneserOptMatrix m` equals `1`. -/
theorem kneserOptMatrix_diag {m : ℕ} (hm : 3 ≤ m) (i : Fin (m.choose 2)) :
    kneserOptMatrix m i i = 1 := by
  have hm2 : (m : ℝ) - 2 ≠ 0 := (real_sub_two_pos hm).ne'
  rw [kneserOptMatrix_apply, Finset.inter_self, ((pairFinEquiv m).symm i).2]
  push_cast; field_simp [hm2]; ring

private noncomputable def kneserPerpOrthonormalBasis {m : ℕ} (hm : 1 ≤ m) :
    OrthonormalBasis (Fin (m - 1)) ℝ
      (Submodule.span ℝ {(WithLp.toLp 2 (1 : Fin m → ℝ) : EuclideanSpace ℝ (Fin m))})ᗮ :=
  let oneVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (1 : Fin m → ℝ)
  have hone : oneVec ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, hm⟩) h
    simp [oneVec] at h0
  have hfin : Module.finrank ℝ (Submodule.span ℝ {oneVec})ᗮ = m - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {oneVec})
    rw [finrank_span_singleton hone, finrank_euclideanSpace_fin (𝕜 := ℝ)] at hsum; omega
  (stdOrthonormalBasis ℝ (Submodule.span ℝ {oneVec})ᗮ).reindex (finCongr hfin)

private noncomputable def kneserPerpBasisMatrix {m : ℕ} (hm : 1 ≤ m) :
    Matrix (Fin m) (Fin (m - 1)) ℝ :=
  Matrix.of fun a k ↦ (kneserPerpOrthonormalBasis hm k : EuclideanSpace ℝ (Fin m)).ofLp a

private lemma kneserPerpBasisMatrix_spec {m : ℕ} (hm : 1 ≤ m) :
    (∀ k : Fin (m - 1), (kneserPerpBasisMatrix hm).col k ∈ kneserOnePerp m) ∧
    (kneserPerpBasisMatrix hm)ᵀ * kneserPerpBasisMatrix hm = 1 ∧
    kneserPerpBasisMatrix hm * (kneserPerpBasisMatrix hm)ᵀ =
      (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / (m : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  let oneVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (1 : Fin m → ℝ)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (Submodule.span ℝ {oneVec})ᗮ
  let b := kneserPerpOrthonormalBasis hm
  have hcol : ∀ k : Fin (m - 1), (kneserPerpBasisMatrix hm).col k ∈ kneserOnePerp m := fun k ↦ by
    have hmem := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k).property
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hmem; rw [mem_kneserOnePerp_iff]
    simpa [kneserPerpBasisMatrix, b, oneVec, dotProduct, star_trivial] using hmem
  have hBtB : (kneserPerpBasisMatrix hm)ᵀ * kneserPerpBasisMatrix hm = 1 := by
    ext k₁ k₂; have horth := (orthonormal_iff_ite.mp b.orthonormal) k₁ k₂
    change inner ℝ (b k₁ : EuclideanSpace ℝ (Fin m)) (b k₂ : EuclideanSpace ℝ (Fin m)) = _ at horth
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa [kneserPerpBasisMatrix, b, Matrix.mul_apply, dotProduct, star_trivial,
      Matrix.one_apply, eq_comm, mul_comm] using horth
  have hBBt : kneserPerpBasisMatrix hm * (kneserPerpBasisMatrix hm)ᵀ =
      (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / (m : ℝ)) • Matrix.of fun _ _ ↦ (1 : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext a b'
    let ea : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) a 1)
    let eb : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) b' 1)
    let w : EuclideanSpace ℝ (Fin m) := eb - (1 / (m : ℝ)) • oneVec
    have hw : w ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
        EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ i : Fin m, (Pi.single (M := fun _ ↦ ℝ) b' 1 i - (1 / (m : ℝ)) * 1) * 1 = 0
      simp [Finset.sum_sub_distrib, hm_ne]
    have hinner_e : ∀ (i : Fin m) (v : EuclideanSpace ℝ (Fin m)),
        inner ℝ (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) i 1) :
          EuclideanSpace ℝ (Fin m)) v = v.ofLp i := fun i v ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Pi.single_apply]
    have hcoeff : ∀ k : Fin (m - 1),
        inner ℝ (b k) (⟨w, hw⟩ : W) = kneserPerpBasisMatrix hm b' k := fun k ↦ by
      change inner ℝ (b k : EuclideanSpace ℝ (Fin m)) w = _
      have hbk_perp : inner ℝ (b k : EuclideanSpace ℝ (Fin m)) oneVec = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k).property
      rw [inner_sub_right, inner_smul_right, hbk_perp, mul_zero, sub_zero, real_inner_comm]
      exact hinner_e b' (b k : EuclideanSpace ℝ (Fin m))
    have hrepr' : w.ofLp a = ∑ k : Fin (m - 1),
        kneserPerpBasisMatrix hm b' k * (b k : EuclideanSpace ℝ (Fin m)).ofLp a := by
      have hsub : (w : EuclideanSpace ℝ (Fin m)) =
          ∑ k : Fin (m - 1),
            inner ℝ (b k) (⟨w, hw⟩ : W) • (b k : EuclideanSpace ℝ (Fin m)) := by
        simpa [Submodule.coe_sum] using congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩).symm
      rw [← hinner_e a w]; conv_lhs => rw [hsub]
      rw [inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, hcoeff k, hinner_e a (b k : EuclideanSpace ℝ (Fin m))]
    have hmul_sum : ∑ k : Fin (m - 1),
          kneserPerpBasisMatrix hm a k * (kneserPerpBasisMatrix hm)ᵀ k b' =
        ∑ k : Fin (m - 1), kneserPerpBasisMatrix hm b' k *
          (b k : EuclideanSpace ℝ (Fin m)).ofLp a := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Matrix.mul_apply, hmul_sum, ← hrepr']
    change Pi.single (M := fun _ ↦ ℝ) b' 1 a - (1 / (m : ℝ)) * 1 =
      (if a = b' then 1 else 0) - (1 / (m : ℝ)) * 1
    simp [Pi.single_apply]
  exact ⟨hcol, hBtB, hBBt⟩

private lemma kneser_param_setup {m : ℕ} (hm : 3 ≤ m) :
    let B := kneserPerpBasisMatrix (by omega : 1 ≤ m)
    let U := kneserIncidence m * B
    let M₀ : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
      ((m : ℝ) / (2 * ((m : ℝ) - 2))) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    LinearIndependent ℝ (fun j ↦ U.col j) ∧
    Submodule.span ℝ (Set.range fun j ↦ U.col j) = kneserTopSubspace m ∧
    U * M₀ * Uᵀ = kneserOptMatrix m ∧ M₀ ∈ paramOptSet U ∧ M₀.PosDef := by
  intro B U M₀; have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := real_sub_two_pos hm
  obtain ⟨hBcol, hBB, hBBt⟩ := kneserPerpBasisMatrix_spec hm1
  have hJB : (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) * B = 0 := by
    ext a k; simpa [Matrix.mul_apply] using mem_kneserOnePerp_iff.mp (hBcol k)
  have hUtU : Uᵀ * U = ((m : ℝ) - 2) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
    calc Uᵀ * U = Bᵀ * (((kneserIncidence m)ᵀ * kneserIncidence m) * B) := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Bᵀ * (((m : ℝ) - 2) • (1 : Matrix (Fin m) (Fin m) ℝ) +
            Matrix.of fun _ _ ↦ (1 : ℝ)) * B := by
          rw [kneserIncidence_transpose_mul_self, Matrix.mul_assoc]
      _ = ((m : ℝ) - 2) • (Bᵀ * B) + Bᵀ * ((Matrix.of fun _ _ ↦ (1 : ℝ)) * B) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = ((m : ℝ) - 2) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) := by
          rw [hBB, hJB, Matrix.mul_zero, add_zero]
  have hli : LinearIndependent ℝ (fun j ↦ U.col j) := by
    rw [← Matrix.mulVec_injective_iff]; intro c₁ c₂ hc
    have hmul : (Uᵀ * U) *ᵥ (c₁ - c₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hc, sub_self, Matrix.mulVec_zero]
    rw [hUtU, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_left hm2_pos.ne')
  have hspanU : Submodule.span ℝ (Set.range fun j ↦ U.col j) = kneserTopSubspace m := by
    rw [← Matrix.range_mulVecLin]; ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mem_kneserTopSubspace_iff]
    constructor
    · rintro ⟨c, rfl⟩; refine ⟨B *ᵥ c, ?_, by simp [U, Matrix.mulVec_mulVec]⟩
      rw [mem_kneserOnePerp_iff]
      have hsum : ∑ a : Fin m, (B *ᵥ c) a = ∑ k : Fin (m - 1), (∑ a : Fin m, B a k) * c k := by
        simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hsum]; exact Finset.sum_eq_zero fun k _ ↦ by
        rw [show ∑ a : Fin m, B a k = 0 from mem_kneserOnePerp_iff.mp (hBcol k), zero_mul]
    · rintro ⟨f, hf, rfl⟩; refine ⟨Bᵀ *ᵥ f, ?_⟩
      have hBf : B *ᵥ (Bᵀ *ᵥ f) = f := by
        rw [Matrix.mulVec_mulVec, hBBt, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        have hJf : (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) *ᵥ f = 0 := by
          ext a; simpa [Matrix.mulVec, dotProduct] using mem_kneserOnePerp_iff.mp hf
        rw [hJf, smul_zero, sub_zero]
      change (kneserIncidence m * B) *ᵥ (Bᵀ *ᵥ f) = _; rw [← Matrix.mulVec_mulVec, hBf]
  have hUM₀U : U * M₀ * Uᵀ = kneserOptMatrix m := by
    let c : ℝ := (m : ℝ) / (2 * ((m : ℝ) - 2))
    have hNJNt : kneserIncidence m * (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) *
        (kneserIncidence m)ᵀ = Matrix.of fun _ _ : Fin (m.choose 2) ↦ (4 : ℝ) := by
      ext i j
      have hrow : ∀ r, ∑ a : Fin m, kneserIncidence m r a = 2 := fun r ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrFun (kneserIncidence_mulVec_one m) r
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.transpose_apply, hrow i]
      rw [← Finset.mul_sum, hrow j]; norm_num
    have hUU : U * M₀ * Uᵀ = c • (kneserIncidence m * (kneserIncidence m)ᵀ - (1 / (m : ℝ)) •
        (kneserIncidence m * (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) * (kneserIncidence m)ᵀ)) := by
      calc U * M₀ * Uᵀ = c • (kneserIncidence m * (B * Bᵀ) * (kneserIncidence m)ᵀ) := by
            simp only [M₀, c, U, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by
            rw [hBBt]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    rw [hUU, hNJNt]; ext i j
    have hNNt : (kneserIncidence m * (kneserIncidence m)ᵀ) i j =
        ((((pairFinEquiv m).symm i).1 ∩ ((pairFinEquiv m).symm j).1).card : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, kneserIncidence_apply]
      have hite : ∀ a : Fin m, (if a ∈ ((pairFinEquiv m).symm i).1 then (1 : ℝ) else 0) *
          (if a ∈ ((pairFinEquiv m).symm j).1 then 1 else 0) =
          if a ∈ ((pairFinEquiv m).symm i).1 ∩ ((pairFinEquiv m).symm j).1 then 1 else 0 :=
        fun a ↦ by by_cases ha : a ∈ ((pairFinEquiv m).symm i).1 <;>
          by_cases hb : a ∈ ((pairFinEquiv m).symm j).1 <;> simp [ha, hb]
      simp_rw [hite, Finset.sum_boole, Finset.filter_univ_mem]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, hNNt,
      kneserOptMatrix_apply, c]; field_simp [hm_pos.ne', hm2_pos.ne']
  have hM₀_pd : M₀.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul _)) fun x hx ↦ ?_
    rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (div_pos hm_pos (by linarith)) (dotProduct_self_pos_of_ne_zero hx)
  have hM₀_mem : M₀ ∈ paramOptSet U := by
    rw [mem_paramOptSet_iff_mul_transpose_diag]
    refine ⟨Matrix.isSymm_one.smul _, hM₀_pd.posSemidef, fun i ↦ ?_⟩
    rw [hUM₀U]; exact kneserOptMatrix_diag hm i
  exact ⟨hli, hspanU, hUM₀U, hM₀_mem, hM₀_pd⟩

/-- For `3 ≤ m`, `MaxCut.kneserOptMatrix m` belongs to `Matrix.elliptope (m.choose 2)`. -/
theorem kneserOptMatrix_mem_elliptope {m : ℕ} (hm : 3 ≤ m) :
    kneserOptMatrix m ∈ Matrix.elliptope (m.choose 2) := by
  obtain ⟨hli, hspanU, hUM₀U, hM₀_mem, _⟩ := kneser_param_setup hm
  rw [← hUM₀U]; exact ((bijOn_paramOptSet (kneserTopSubspace m) _ hli hspanU).mapsTo hM₀_mem).1

/-- For `3 ≤ m`, `MaxCut.kneserOptMatrix m` has rank `m - 1`. -/
theorem kneserOptMatrix_rank {m : ℕ} (hm : 3 ≤ m) : (kneserOptMatrix m).rank = m - 1 := by
  obtain ⟨hli, _, hUM₀U, _, hM₀_pd⟩ := kneser_param_setup hm
  rw [← hUM₀U, rank_mul_mul_transpose_of_linearIndependent hli]
  have hker : LinearMap.ker
      (((m : ℝ) / (2 * ((m : ℝ) - 2))) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)).mulVecLin =
      ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]; intro v hv; by_contra hv0
    have hpos := hM₀_pd.dotProduct_mulVec_pos hv0; simp [hv] at hpos
  have hfn := LinearMap.finrank_range_add_finrank_ker
    (((m : ℝ) / (2 * ((m : ℝ) - 2))) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)).mulVecLin
  change _ + Module.finrank ℝ _ = _ at hfn
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfn; exact hfn

/-- For `5 ≤ m`, the optimal face of `WeightedGraph.ofSimpleGraph (kneserGraphFin m)` is the
singleton `{kneserOptMatrix m}` (via `\label{lem:span}`). -/
theorem kneser_optFace_eq_singleton {m : ℕ} (hm : 5 ≤ m) :
    (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).optFace = {kneserOptMatrix m} := by
  let G := WeightedGraph.ofSimpleGraph (kneserGraphFin m)
  let B := kneserPerpBasisMatrix (by omega : 1 ≤ m); let U := kneserIncidence m * B
  let M₀ : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
    ((m : ℝ) / (2 * ((m : ℝ) - 2))) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
  obtain ⟨hli, hspanU, hUM₀U, hM₀_mem, hM₀_pd⟩ := kneser_param_setup (by omega : 3 ≤ m)
  obtain ⟨_, _, _, _, _, hpsd, heig_eq, _⟩ := kneserSpec hm
  obtain ⟨hBcol, hBB, _⟩ := kneserPerpBasisMatrix_spec (by omega : 1 ≤ m)
  have hspanSym : symMatrixSubmodule (m - 1) ≤
      Submodule.span ℝ (Set.range fun i : Fin (m.choose 2) ↦
        Matrix.of fun a b ↦ U i a * U i b) := by
    rw [symMatrixSubmodule_le_span_iff]; intro M hMsymm hquad
    let M_tilde : Matrix (Fin m) (Fin m) ℝ := B * M * Bᵀ
    have hMt_symm : M_tilde.IsSymm := by
      simp only [M_tilde, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
        hMsymm.eq, Matrix.mul_assoc]
    have hBt1 : Bᵀ *ᵥ (1 : Fin m → ℝ) = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct] using mem_kneserOnePerp_iff.mp (hBcol k)
    have hMt1 : M_tilde *ᵥ (1 : Fin m → ℝ) = 0 := by
      dsimp [M_tilde]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBt1,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    have hpair : ∀ a b : Fin m, a ≠ b → M_tilde a a + 2 * M_tilde a b + M_tilde b b = 0 := by
      intro a b hab; let i := pairFinEquiv m ⟨{a, b}, Finset.card_pair hab⟩
      have hNi : (fun a' : Fin m ↦ kneserIncidence m i a') =
          Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) := by
        ext a'; rw [kneserIncidence_apply]; dsimp only [i]; rw [Equiv.symm_apply_apply]
        by_cases ha' : a' = a
        · subst ha'; simp [hab]
        · by_cases hb' : a' = b
          · subst hb'; simp [ha']
          · simp [ha', hb']
      have hUi : (fun k ↦ U i k) = Bᵀ *ᵥ (fun a' ↦ kneserIncidence m i a') := by
        ext k; simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      have hqi := hquad i
      have hrewrite : (fun a' ↦ kneserIncidence m i a') ⬝ᵥ
          (M_tilde *ᵥ fun a' ↦ kneserIncidence m i a') =
          (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) := by
        calc (fun a' ↦ kneserIncidence m i a') ⬝ᵥ
              (M_tilde *ᵥ fun a' ↦ kneserIncidence m i a')
            = ((fun a' ↦ kneserIncidence m i a') ᵥ* B) ⬝ᵥ
                (M *ᵥ (Bᵀ *ᵥ fun a' ↦ kneserIncidence m i a')) := by
              simp only [M_tilde, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = (fun k ↦ U i k) ⬝ᵥ (M *ᵥ fun k ↦ U i k) := by rw [← Matrix.mulVec_transpose, ← hUi]
      rw [← hrewrite, hNi] at hqi
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
        single_dotProduct, Matrix.col_apply, hMt_symm.apply a b] at hqi; linarith
    let δ : Fin m → ℝ := fun a ↦ M_tilde a a; let T : ℝ := ∑ a : Fin m, δ a
    have hsum_row : ∀ a : Fin m, ((m : ℝ) - 4) * δ a + T = 0 := fun a ↦ by
      have h0 : ∑ b ∈ Finset.univ.erase a, (M_tilde a a + 2 * M_tilde a b + M_tilde b b) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ hpair a b (Finset.mem_erase.mp hb).1.symm
      simp only [Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at h0
      have hM_erase : ∑ b ∈ Finset.univ.erase a, M_tilde a b = -δ a := by
        have hrow0 : ∑ b : Fin m, M_tilde a b = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hMt1 a
        linarith [Finset.add_sum_erase Finset.univ (fun b ↦ M_tilde a b) (Finset.mem_univ a)]
      have hδ_erase : ∑ b ∈ Finset.univ.erase a, M_tilde b b = T - δ a := by
        dsimp [T, δ]; linarith [Finset.add_sum_erase Finset.univ δ (Finset.mem_univ a)]
      rw [Nat.cast_sub (by omega : 1 ≤ m), hM_erase, hδ_erase] at h0
      norm_num at h0; dsimp [δ] at h0 ⊢; linarith
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hT0 : T = 0 := by
      have hsumT : ∑ a : Fin m, (((m : ℝ) - 4) * δ a + T) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ hsum_row a
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsumT
      have h2m4 : (2 * (m : ℝ) - 4) * T = 0 := by dsimp [T] at hsumT ⊢; linarith
      exact (mul_eq_zero.mp h2m4).resolve_left (by linarith)
    have hδ0 : ∀ a : Fin m, δ a = 0 := fun a ↦
      (mul_eq_zero.mp (by simpa [hT0] using hsum_row a)).resolve_left (by linarith)
    have hMt0 : M_tilde = 0 := by
      ext a b; simp only [Matrix.zero_apply]; by_cases hab : a = b
      · subst hab; exact hδ0 a
      · linarith [hpair a b hab, hδ0 a, hδ0 b]
    calc M = (Bᵀ * B) * M * (Bᵀ * B) := by rw [hBB, Matrix.one_mul, Matrix.mul_one]
      _ = Bᵀ * M_tilde * B := by simp only [M_tilde, Matrix.mul_assoc]
      _ = 0 := by rw [hMt0, Matrix.mul_zero, Matrix.zero_mul]
  have hres := optFace_eq_singleton_of_span_of_posSemidef G hpsd U hli (hspanU.trans heig_eq.symm)
    hspanSym hM₀_mem hM₀_pd
  have hopt : U * M₀ * Uᵀ = kneserOptMatrix m := hUM₀U
  rw [← hopt]; exact hres.1

/-- **Main Kneser graph theorem**: for `5 ≤ m`, `kneserGraphFin m` is
connected, has unique optimal solution `kneserOptMatrix m` of rank `m - 1`, and attains the
Barvinok–Pataki bound `optRank = m - 1 = rbp (m.choose 2)`. -/
theorem kneser_spec {m : ℕ} (hm : 5 ≤ m) :
    let G := WeightedGraph.ofSimpleGraph (kneserGraphFin m)
    (kneserGraphFin m).Connected ∧
    G.IsUniqueOpt (kneserOptMatrix m) ∧
    (kneserOptMatrix m).rank = m - 1 ∧
    G.optRank = m - 1 ∧
    G.optRank = rbp (m.choose 2) := by
  intro G
  have hconn := kneserGraphFin_connected hm
  have huniq : G.IsUniqueOpt (kneserOptMatrix m) :=
    (G.isUniqueOpt_iff).mpr (kneser_optFace_eq_singleton hm)
  have hrk_mat : (kneserOptMatrix m).rank = m - 1 := kneserOptMatrix_rank (by omega)
  have hrk_opt : G.optRank = m - 1 := by rw [G.optRank_eq_of_isUniqueOpt huniq, hrk_mat]
  have hrbp : rbp (m.choose 2) = m - 1 := by
    rw [Nat.choose_two_right]; exact rbp_choose_two (by omega : 1 ≤ m)
  exact ⟨hconn, huniq, hrk_mat, hrk_opt, hrk_opt.trans hrbp.symm⟩

/-! ### 6. Entrywise square and SDP optimal value -/

/-- The entrywise square `X* ∘ X*` of `MaxCut.kneserOptMatrix m`. -/
def kneserSqMatrix (m : ℕ) : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ :=
  Matrix.of fun i j ↦ (kneserOptMatrix m i j) ^ 2

/-- Definitional equation for `MaxCut.kneserSqMatrix`. -/
theorem kneserSqMatrix_def (m : ℕ) :
    kneserSqMatrix m = Matrix.of fun i j ↦ (kneserOptMatrix m i j) ^ 2 := rfl

@[simp, grind =]
theorem kneserSqMatrix_apply (m : ℕ) (i j : Fin (m.choose 2)) :
    kneserSqMatrix m i j = (kneserOptMatrix m i j) ^ 2 := rfl

/-- `kneserSqMatrix m` is the Hadamard square `kneserOptMatrix m ⊙ kneserOptMatrix m`. -/
theorem kneserSqMatrix_eq_hadamard (m : ℕ) :
    kneserSqMatrix m = kneserOptMatrix m ⊙ kneserOptMatrix m := by ext i j; simp [sq]

/-- For any Gram factorization `X = U * Uᵀ`, the entrywise square `(X i j)^2` equals the
Frobenius inner product of the row outer products `u_i u_iᵀ` and `u_j u_jᵀ`. -/
theorem sq_mul_transpose_eq_sum_rowOuter {n g : ℕ} (U : Matrix (Fin n) (Fin g) ℝ) (i j : Fin n) :
    ((U * Uᵀ) i j) ^ 2 = ∑ a : Fin g, ∑ b : Fin g, (U i a * U i b) * (U j a * U j b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- For `3 ≤ m`, `kneserOptMatrix m` factors as `U * Uᵀ` for a unit-row matrix
`U ∈ Matrix.unitRowMatrices (m.choose 2) (m - 1)` whose row outer products have Frobenius
inner products `kneserSqMatrix m i j`. -/
theorem kneserSqMatrix_eq_gram_rowOuter {m : ℕ} (hm : 3 ≤ m) :
    ∃ U ∈ Matrix.unitRowMatrices (m.choose 2) (m - 1),
      U * Uᵀ = kneserOptMatrix m ∧
      ∀ i j, kneserSqMatrix m i j =
        ∑ a : Fin (m - 1), ∑ b : Fin (m - 1), (U i a * U i b) * (U j a * U j b) := by
  obtain ⟨_, _, hUM₀U, _, _⟩ := kneser_param_setup hm
  let c : ℝ := (m : ℝ) / (2 * ((m : ℝ) - 2))
  let B := kneserPerpBasisMatrix (by omega : 1 ≤ m)
  let U : Matrix (Fin (m.choose 2)) (Fin (m - 1)) ℝ :=
    Real.sqrt c • (kneserIncidence m * B)
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := real_sub_two_pos hm
  have hc_nn : 0 ≤ c := div_nonneg (Nat.cast_nonneg m) (by linarith)
  have hUU : U * Uᵀ = kneserOptMatrix m := by
    calc U * Uᵀ = (Real.sqrt c * Real.sqrt c) •
            ((kneserIncidence m * B) * (kneserIncidence m * B)ᵀ) := by
          simp only [U, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (kneserIncidence m * B) *
            (c • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)) * (kneserIncidence m * B)ᵀ := by
          rw [Real.mul_self_sqrt hc_nn]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = kneserOptMatrix m := by dsimp only [c]; exact hUM₀U
  refine ⟨U, ?_, hUU, fun i j ↦ ?_⟩
  · rw [Matrix.mem_unitRowMatrices_iff_isStandardized_mul_transpose_self, hUU]
    exact fun i ↦ kneserOptMatrix_diag hm i
  · rw [kneserSqMatrix_apply, ← hUU]; exact sq_mul_transpose_eq_sum_rowOuter U i j

/-- The adjacency matrix of `(kneserGraphFin m)ᶜ` (the triangular / Johnson graph `J(m, 2)`)
equals `J - I - A`. -/
theorem compl_adjMatrix_kneserGraphFin (m : ℕ) :
    ((kneserGraphFin m)ᶜ).adjMatrix ℝ =
      (Matrix.of fun _ _ : Fin (m.choose 2) ↦ (1 : ℝ)) - 1 - (kneserGraphFin m).adjMatrix ℝ := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    SimpleGraph.compl_adj]
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_self, SimpleGraph.irrefl]
  · by_cases hadj : (kneserGraphFin m).Adj i j
    · simp only [hij, ne_eq, not_false_eq_true, hadj, not_true_eq_false, and_false, ↓reduceIte,
        sub_zero]; norm_num
    · simp only [hij, ne_eq, not_false_eq_true, hadj, not_false_eq_true, and_self, ↓reduceIte,
        sub_zero]

/-- **Entrywise square expansion**: for `3 ≤ m`,
`kneserSqMatrix m = I + ((m - 4)^2 / (4 * (m - 2)^2)) • B + (4 / (m - 2)^2) • A`,
where `B = J - I - A` and `A = (kneserGraphFin m).adjMatrix ℝ`. -/
theorem kneserSqMatrix_eq_comb {m : ℕ} (hm : 3 ≤ m) :
    kneserSqMatrix m =
      (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) +
        (((m : ℝ) - 4) ^ 2 / (4 * ((m : ℝ) - 2) ^ 2)) •
          ((Matrix.of fun _ _ : Fin (m.choose 2) ↦ (1 : ℝ)) - 1 -
            (kneserGraphFin m).adjMatrix ℝ) +
        (4 / ((m : ℝ) - 2) ^ 2) • (kneserGraphFin m).adjMatrix ℝ := by
  have hm2 : (m : ℝ) - 2 ≠ 0 := (real_sub_two_pos hm).ne'
  ext i j; let e := (pairFinEquiv m).symm i; let f := (pairFinEquiv m).symm j
  by_cases hij : i = j
  · subst hij; rw [kneserSqMatrix_apply, kneserOptMatrix_diag hm i]; simp
  · by_cases hadj : (kneserGraphFin m).Adj i j
    · have hinter : (e.1 ∩ f.1).card = 0 := by
        rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
        exact (kneserGraphFin_adj m i j).mp hadj
      simp only [kneserSqMatrix_apply, kneserOptMatrix_apply, show (pairFinEquiv m).symm i = e
        from rfl, show (pairFinEquiv m).symm j = f from rfl, hinter, Nat.cast_zero, mul_zero,
        zero_sub, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
        Matrix.sub_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply, hadj, smul_eq_mul]
      field_simp [hm2]; ring
    · have hndisj : ¬ Disjoint e.1 f.1 := fun hd ↦ hadj ((kneserGraphFin_adj m i j).mpr hd)
      have hpos : 0 < (e.1 ∩ f.1).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hndisj)
      have hlt : (e.1 ∩ f.1).card < 2 := by
        have hss : e.1 ∩ f.1 ⊂ e.1 := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq ↦ hij <| (pairFinEquiv m).symm.injective <|
            Subtype.ext <| Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
              (by rw [e.2, f.2])⟩
        simpa [e.2] using Finset.card_lt_card hss
      have hinter : (e.1 ∩ f.1).card = 1 := by omega
      simp only [kneserSqMatrix_apply, kneserOptMatrix_apply, show (pairFinEquiv m).symm i = e
        from rfl, show (pairFinEquiv m).symm j = f from rfl, hinter, Nat.cast_one, mul_one,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, Matrix.sub_apply,
        Matrix.of_apply, SimpleGraph.adjMatrix_apply, hadj, smul_eq_mul]
      field_simp [hm2]; ring

/-- **Eigenvalues of `kneserSqMatrix m`**: for `3 ≤ m`, `kneserSqMatrix m`
has eigenvalue `m / 2` on `span {1}`, `m * (m - 4)^2 / (4 * (m - 2)^2)` on
`kneserTopSubspace m`, and `m^2 / (2 * (m - 2)^2)` on `kneserBotSubspace m`.
At `m = 4`, the middle eigenvalue vanishes. -/
theorem kneserSqMatrix_eigenvalues {m : ℕ} (hm : 3 ≤ m) :
    (Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ≤
      Module.End.eigenspace (Matrix.toLin' (kneserSqMatrix m)) ((m : ℝ) / 2)) ∧
    (kneserTopSubspace m ≤
      Module.End.eigenspace (Matrix.toLin' (kneserSqMatrix m))
        ((m : ℝ) * ((m : ℝ) - 4) ^ 2 / (4 * ((m : ℝ) - 2) ^ 2))) ∧
    (kneserBotSubspace m ≤
      Module.End.eigenspace (Matrix.toLin' (kneserSqMatrix m))
        ((m : ℝ) ^ 2 / (2 * ((m : ℝ) - 2) ^ 2))) ∧
    ((4 : ℝ) * ((4 : ℝ) - 4) ^ 2 / (4 * ((4 : ℝ) - 2) ^ 2) = 0) := by
  have hm2 : (m : ℝ) - 2 ≠ 0 := (real_sub_two_pos hm).ne'
  let A := (kneserGraphFin m).adjMatrix ℝ
  let J : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ := Matrix.of fun _ _ ↦ 1
  let cB : ℝ := ((m : ℝ) - 4) ^ 2 / (4 * ((m : ℝ) - 2) ^ 2); let cA : ℝ := 4 / ((m : ℝ) - 2) ^ 2
  have hQ : kneserSqMatrix m = (1 - cB) • (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) +
      cB • J + (cA - cB) • A := by
    rw [kneserSqMatrix_eq_comb hm]; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, J, A, cB, cA]; ring
  have hJ1 : J *ᵥ (1 : Fin (m.choose 2) → ℝ) =
      ((m.choose 2 : ℕ) : ℝ) • (1 : Fin (m.choose 2) → ℝ) := by
    ext i; simp [J, Matrix.mulVec, dotProduct]
  have hA1 : A *ᵥ (1 : Fin (m.choose 2) → ℝ) =
      (((m - 2).choose 2 : ℕ) : ℝ) • (1 : Fin (m.choose 2) → ℝ) := by
    ext i; simpa [A] using SimpleGraph.adjMatrix_mulVec_const_apply_of_regular
      (α := ℝ) (kneserGraphFin_isRegularOfDegree m) (a := (1 : ℝ)) (v := i)
  have hspec1 : Submodule.span ℝ {(1 : Fin (m.choose 2) → ℝ)} ≤
      Module.End.eigenspace (Matrix.toLin' (kneserSqMatrix m)) ((m : ℝ) / 2) := by
    rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_eigenspace_toLin'_iff,
      hQ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hJ1, hA1]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      cast_choose_two m, cast_choose_two (m - 2), Nat.cast_sub (by omega : 2 ≤ m)]
    dsimp [cB, cA]; field_simp [hm2]; ring
  have horth_mul : ∀ (x : Fin (m.choose 2) → ℝ) (a : ℝ),
      (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ x = 0 → A *ᵥ x = a • x →
      kneserSqMatrix m *ᵥ x = ((1 - cB) + (cA - cB) * a) • x := fun x a h1x hAx ↦ by
    have hJx : J *ᵥ x = 0 := by ext i; simpa [J, Matrix.mulVec, dotProduct] using h1x
    rw [hQ, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hJx, smul_zero, add_zero, hAx]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hspec1, fun x hx ↦ ?_, fun x hx ↦ ?_, by norm_num⟩
  · obtain ⟨f, hf, rfl⟩ := mem_kneserTopSubspace_iff.mp hx
    have h1x : (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ (kneserIncidence m *ᵥ f) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        kneserIncidence_transpose_mulVec_one, smul_dotProduct, one_dotProduct,
        mem_kneserOnePerp_iff.mp hf, smul_zero]
    rw [mem_eigenspace_toLin'_iff, horth_mul _ (3 - (m : ℝ)) h1x
      (adjMatrix_kneserGraphFin_mulVec_of_mem_topSubspace hm
        (mem_kneserTopSubspace_iff.mpr ⟨f, hf, rfl⟩))]
    congr 1; dsimp [cB, cA]; field_simp [hm2]; ring
  · have hxker : x ∈ LinearMap.ker (kneserIncidence m)ᵀ.mulVecLin := by
      rwa [← kneserBotSubspace_eq_ker (by omega : 1 ≤ m)]
    have h1x : (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ x = 0 := by
      rw [dotProduct_comm]
      exact (mem_kneserBotSubspace_iff.mp hx) _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
    rw [mem_eigenspace_toLin'_iff, horth_mul _ 1 h1x
      ((adjMatrix_kneserGraphFin_mulVec_of_mem_ker hxker).trans (one_smul ℝ x).symm)]
    congr 1; dsimp [cB, cA]; field_simp [hm2]; ring

/-- For `5 ≤ m`, `kneserSqMatrix m` is positive definite (giving nonsingularity of the
diagonal system in `\label{rem:square}`). -/
theorem kneserSqMatrix_posDef {m : ℕ} (hm : 5 ≤ m) :
    (kneserSqMatrix m).PosDef := by
  obtain ⟨h1, hE, hBot, _⟩ := kneserSqMatrix_eigenvalues (by omega : 3 ≤ m)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; simp [Finset.inter_comm])) fun x hx ↦ ?_
  obtain ⟨c, y, z, hy, hz, hxz, h1y, h1z, hyz⟩ := kneser_space_decomp x
  let l1 : ℝ := (m : ℝ) / 2
  let l2 : ℝ := (m : ℝ) * ((m : ℝ) - 4) ^ 2 / (4 * ((m : ℝ) - 2) ^ 2)
  let l3 : ℝ := (m : ℝ) ^ 2 / (2 * ((m : ℝ) - 2) ^ 2)
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm4 : (0 : ℝ) < (m : ℝ) - 4 := by linarith
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := real_sub_two_pos (by omega)
  have hl1 : 0 < l1 := by dsimp [l1]; linarith
  have hl2 : 0 < l2 := by dsimp [l2]; positivity
  have hl3 : 0 < l3 := by dsimp [l3]; positivity
  have hQ1 : kneserSqMatrix m *ᵥ (1 : Fin (m.choose 2) → ℝ) = l1 • 1 :=
    mem_eigenspace_toLin'_iff.mp (h1 (Submodule.subset_span rfl))
  have hQy : kneserSqMatrix m *ᵥ y = l2 • y := mem_eigenspace_toLin'_iff.mp (hE hy)
  have hQz : kneserSqMatrix m *ᵥ z = l3 • z := mem_eigenspace_toLin'_iff.mp (hBot hz)
  rw [star_trivial, (dotProduct_ortho_decomp hxz h1y h1z hyz hQ1 hQy hQz).2]
  have hxx_pos := dotProduct_self_pos_of_ne_zero hx
  have hxx_dec : x ⬝ᵥ x = (1 : ℝ) * (c ^ 2 * ((1 : Fin (m.choose 2) → ℝ) ⬝ᵥ 1)) +
      (1 : ℝ) * (y ⬝ᵥ y) + (1 : ℝ) * (z ⬝ᵥ z) := by
    have hone : ∀ u : Fin (m.choose 2) → ℝ,
        (1 : Matrix (Fin (m.choose 2)) (Fin (m.choose 2)) ℝ) *ᵥ u = (1 : ℝ) • u := fun _ ↦ by simp
    simpa only [Matrix.one_mulVec] using
      (dotProduct_ortho_decomp hxz h1y h1z hyz (hone 1) (hone y) (hone z)).2
  have h11 : 0 ≤ (1 : Fin (m.choose 2) → ℝ) ⬝ᵥ 1 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hc2 : 0 ≤ c ^ 2 * ((1 : Fin (m.choose 2) → ℝ) ⬝ᵥ 1) := mul_nonneg (sq_nonneg _) h11
  have hmin : 0 < min l1 (min l2 l3) := lt_min hl1 (lt_min hl2 hl3)
  have hmin1 : min l1 (min l2 l3) ≤ l1 := min_le_left _ _
  have hmin2 : min l1 (min l2 l3) ≤ l2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : min l1 (min l2 l3) ≤ l3 := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [mul_pos hmin hxx_pos]

/-- **Remark `\label{rem:value}`**: for `3 ≤ m` (in particular `5 ≤ m`),
`sdpVal (WeightedGraph.ofSimpleGraph (kneserGraphFin m)) = m^2 * (m - 1) * (m - 3) / 16`. -/
theorem sdpVal_kneserGraphFin {m : ℕ} (hm : 3 ≤ m) :
    (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).sdpVal =
      (m : ℝ) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) - 3) / 16 := by
  let G := WeightedGraph.ofSimpleGraph (kneserGraphFin m)
  let lam : ℝ := (((m - 2).choose 2 : ℕ) : ℝ) + (m : ℝ) - 3
  have hpsd := posSemidef_kneser_topEig_sub_laplacian hm
  have hrange : LinearMap.range (Matrix.toLin' (kneserOptMatrix m)) ≤
      Module.End.eigenspace (Matrix.toLin' G.laplacian) lam := by
    obtain ⟨_, hspanU, hUM₀U, _, _⟩ := kneser_param_setup hm
    let B := kneserPerpBasisMatrix (by omega : 1 ≤ m); let U := kneserIncidence m * B
    let M₀ : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
      ((m : ℝ) / (2 * ((m : ℝ) - 2))) • (1 : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ)
    rw [range_toLin'_le_iff_mulVec_mem]; intro v; rw [← hUM₀U]
    have hmul : (U * M₀ * Uᵀ) *ᵥ v = U *ᵥ (M₀ *ᵥ (Uᵀ *ᵥ v)) := by
      simp only [← Matrix.mulVec_mulVec]
    rw [hmul]
    have hmem : U *ᵥ (M₀ *ᵥ (Uᵀ *ᵥ v)) ∈ kneserTopSubspace m := by
      rw [← hspanU, ← Matrix.range_mulVecLin]; exact ⟨M₀ *ᵥ (Uᵀ *ᵥ v), rfl⟩
    exact kneserTopSubspace_le_eigenspace_laplacian hm hmem
  rw [G.sdpVal_eq_of_posSemidef_of_exists_range_le hpsd
    ⟨kneserOptMatrix m, kneserOptMatrix_mem_elliptope hm, hrange⟩]
  change (m.choose 2 : ℝ) * ((((m - 2).choose 2 : ℕ) : ℝ) + (m : ℝ) - 3) / 4 = _
  rw [cast_choose_two m, cast_choose_two (m - 2), Nat.cast_sub (by omega : 2 ≤ m)]; ring

/-- At `m = 4`, `K(4, 2)` is `1`-regular (`3` disjoint edges) and has optimal rank `1`. -/
theorem kneserGraphFin_four_optRank :
    (WeightedGraph.ofSimpleGraph (kneserGraphFin 4)).optRank = 1 := by
  let G := WeightedGraph.ofSimpleGraph (kneserGraphFin 4)
  have hsdp : G.sdpVal = 3 := by rw [sdpVal_kneserGraphFin (by decide : 3 ≤ 4)]; norm_num
  let S : Finset (Fin (Nat.choose 4 2)) :=
    Finset.univ.filter fun i ↦ (0 : Fin 4) ∈ ((pairFinEquiv 4).symm i).1
  have hcut : G.cutValue S = 3 := by
    rw [WeightedGraph.cutValue_eq_sum_mem_notMem]
    have hedge : ∀ i ∈ S, ∑ j ∈ Finset.univ \ S, G.adj i j = 1 := fun i hi ↦ by
      let e := (pairFinEquiv 4).symm i
      have h0e : (0 : Fin 4) ∈ e.1 := (Finset.mem_filter.mp hi).2
      let f : {s : Finset (Fin 4) // s.card = 2} := ⟨Finset.univ \ e.1, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, e.2]⟩
      let j₀ := pairFinEquiv 4 f
      have hj₀S : j₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        have h0f : (0 : Fin 4) ∈ f.1 := by simpa [j₀, S] using (Finset.mem_filter.mp h).2
        exact (Finset.mem_sdiff.mp h0f).2 h0e⟩
      have hj₀_adj : (kneserGraphFin 4).Adj i j₀ := by
        rw [kneserGraphFin_adj]; dsimp only [j₀, f]; rw [Equiv.symm_apply_apply]
        exact Finset.disjoint_left.mpr fun a ha hfa ↦ (Finset.mem_sdiff.mp hfa).2 ha
      have huniq : ∀ j ∈ Finset.univ \ S, j ≠ j₀ → G.adj i j = 0 := fun j _ hjne ↦ by
        by_contra hne0
        have hadj : (kneserGraphFin 4).Adj i j := by
          simp only [G, WeightedGraph.ofSimpleGraph_adj] at hne0; split_ifs at hne0 <;> simp_all
        have hdisj : Disjoint e.1 ((pairFinEquiv 4).symm j).1 := (kneserGraphFin_adj 4 i j).mp hadj
        apply hjne; apply (pairFinEquiv 4).symm.injective; apply Subtype.ext
        rw [Equiv.symm_apply_apply]
        exact Finset.eq_of_subset_of_card_le (fun a ha ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ a, Finset.disjoint_right.mp hdisj ha⟩)
          (by rw [((pairFinEquiv 4).symm j).2, f.2])
      rw [Finset.sum_eq_single j₀ huniq (fun h ↦ absurd hj₀S h), WeightedGraph.ofSimpleGraph_adj]
      split_ifs; rfl
    have hS_card : S.card = 3 := by
      have hbij : S.card = (Finset.univ.filter fun e : {s : Finset (Fin 4) // s.card = 2} ↦
          (0 : Fin 4) ∈ e.1).card := Finset.card_bij (fun i _ ↦ (pairFinEquiv 4).symm i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ (pairFinEquiv 4).symm.injective h)
        (fun e he ↦ ⟨pairFinEquiv 4 e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp he).2⟩, (pairFinEquiv 4).symm_apply_apply e⟩)
      rw [hbij, card_pair_mem_eq_sub_one (0 : Fin 4)]
    rw [Finset.sum_congr rfl hedge, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]; norm_num
  exact (G.optRank_eq_one_iff_maxCut_eq_sdpVal (by decide)).mpr
    (le_antisymm G.maxCut_le_sdpVal (by rw [hsdp, ← hcut]; exact G.cutValue_le_maxCut S))

/-! ### 7. Isomorphism-invariant corollary -/

/-- **Isomorphism-invariant Kneser graph theorem**: for `5 ≤ m` and ANY simple graph
`H : SimpleGraph (Fin n)` isomorphic to `SimpleGraph.kneserGraph (Fin m) 2` via `φ`,
`H` is connected, has a unique Max-Cut SDP optimum `X` with explicit entry formula
`(m * |(φ.symm i) ∩ (φ.symm j)| - 4) / (2 * (m - 2))` of rank `m - 1`, attains the
Barvinok–Pataki bound `optRank = m - 1 = rbp n`, and has
`sdpVal = m^2 * (m - 1) * (m - 3) / 16`. -/
theorem kneser_iso_spec {m n : ℕ} (hm : 5 ≤ m) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (φ : SimpleGraph.kneserGraph (Fin m) 2 ≃g H) :
    let ψ : kneserGraphFin m ≃g H := (kneserGraphFinIso m).symm.trans φ
    let X : Matrix (Fin n) (Fin n) ℝ := (kneserOptMatrix m).reindex ψ.toEquiv ψ.toEquiv
    let G := WeightedGraph.ofSimpleGraph H
    H.Connected ∧
    G.IsUniqueOpt X ∧
    (∀ i j : Fin n, X i j =
      ((m : ℝ) * (((φ.symm i).1 ∩ (φ.symm j).1).card : ℝ) - 4) / (2 * ((m : ℝ) - 2))) ∧
    X.rank = m - 1 ∧
    G.optRank = m - 1 ∧
    G.optRank = rbp n ∧
    G.sdpVal = (m : ℝ) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) - 3) / 16 := by
  intro ψ X G
  have hconn : H.Connected :=
    φ.connected_iff.mp (SimpleGraph.connected_kneserGraph_two (by simpa using hm))
  have hG_eq : (WeightedGraph.ofSimpleGraph (kneserGraphFin m)).reindex ψ.toEquiv = G :=
    WeightedGraph.reindex_ofSimpleGraph_iso ψ
  obtain ⟨_, huniq_fin, hrk_fin, hopt_fin, hrbp_fin⟩ := kneser_spec hm
  have huniq : G.IsUniqueOpt X := by
    rw [← hG_eq]; exact (WeightedGraph.isUniqueOpt_reindex ψ.toEquiv _ _).mpr huniq_fin
  have hX_entry : ∀ i j : Fin n, X i j =
      ((m : ℝ) * (((φ.symm i).1 ∩ (φ.symm j).1).card : ℝ) - 4) / (2 * ((m : ℝ) - 2)) := by
    intro i j
    have hsym : ∀ k : Fin n, (pairFinEquiv m).symm (ψ.toEquiv.symm k) = φ.symm k := fun k ↦ by
      change (pairFinEquiv m).symm (pairFinEquiv m (φ.symm k)) = φ.symm k
      exact (pairFinEquiv m).symm_apply_apply _
    simp [X, Matrix.reindex_apply, kneserOptMatrix_apply, hsym]
  have hrk_X : X.rank = m - 1 := by simpa [X] using hrk_fin
  have hopt_G : G.optRank = m - 1 := by rw [← hG_eq, WeightedGraph.optRank_reindex, hopt_fin]
  have hn_eq : n = m.choose 2 := by simpa using Fintype.card_congr ψ.toEquiv.symm
  have hrbp_G : G.optRank = rbp n := by rw [hopt_G, congrArg rbp hn_eq, ← hopt_fin, hrbp_fin]
  have hsdp_G : G.sdpVal = (m : ℝ) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) - 3) / 16 := by
    rw [← hG_eq, WeightedGraph.sdpVal_reindex, sdpVal_kneserGraphFin (by omega)]
  exact ⟨hconn, huniq, hX_entry, hrk_X, hopt_G, hrbp_G, hsdp_G⟩

end

end MaxCut
