module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.ExtremalSectionOneComparisons
public import Papers.arxiv_2605_27173.SizeCriticality

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Connected Spectral Radius Condition for Fractional $k$-Factor-Critical Graphs (Theorem 1.2)

This module formalizes **Theorem 1.2** (`\label{th:1.2.}`, Jia–Fan–Liu 2026) from Zhong and Lu
(`arXiv:2605.27173`, Section 1), together with the connectedness, fractional
$k$-factor-criticality, and non-$k$-factor-criticality properties of the extremal graph
`extremalConnectedCriticalGraph` ($K_k \vee (K_{n - k - 3} \cup K_3)$) and a joint non-vacuity
witness:

- `exists_separatedPartition_of_not_isKFactorCritical_connected`: structural reduction for
  fractional $k$-factor-critical graphs that fail to be $k$-factor-critical, producing a
  separator $S$ with $|S| = s \ge k$ and an antitone $(s - k + 2)$-part separated complement
  partition $P$ with $|P_1| \ge 3$ and $2s - k + 6 \le n$.
- `isKFactorCritical_or_iso_extremalConnectedCriticalGraph_of_adjSpectralRadius_ge`
  (**Theorem 1.2**): if $G$ is a connected fractional $k$-factor-critical
  graph of order $n \ge \max\{k + 56, 23k + 20\}$ with $k \ge 1$ and $n \equiv k \pmod{2}$, and
  $\rho(G) \ge \rho(K_k \vee (K_{n - k - 3} \cup K_3))$, then $G$ is $k$-factor-critical unless
  $G \cong K_k \vee (K_{n - k - 3} \cup K_3)$.
- `card_extremalConnectedCriticalGraph_verts`, `connected_extremalConnectedCriticalGraph`,
  `not_isKFactorCritical_extremalConnectedCriticalGraph`,
  `isFractionalKFactorCritical_extremalConnectedCriticalGraph`: order, connectedness ($k \ge 1$),
  non-$k$-factor-criticality, and fractional $k$-factor-criticality of
  `extremalConnectedCriticalGraph n k` for $n \ge k + 6$.
- `theorem_1_2_extremal_witness`: concrete joint non-vacuity witness on
  `extremalConnectedCriticalGraph 57 1`.

## Main declarations

- `exists_separatedPartition_of_not_isKFactorCritical_connected`
- `isKFactorCritical_or_iso_extremalConnectedCriticalGraph_of_adjSpectralRadius_ge` (Theorem 1.2)
- `card_extremalConnectedCriticalGraph_verts`
- `connected_extremalConnectedCriticalGraph`
- `not_isKFactorCritical_extremalConnectedCriticalGraph`
- `isFractionalKFactorCritical_extremalConnectedCriticalGraph`
- `theorem_1_2_extremal_witness`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1:
  `isKFactorCritical_or_iso_extremalConnectedCriticalGraph_of_adjSpectralRadius_ge`,
  `extremalConnectedCriticalGraph` properties, and `theorem_1_2_extremal_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Structural Reduction without Higher Connectivity -/

section StructuralReduction

/-- Structural reduction for fractional `k`-factor-critical graphs without higher-connectivity
assumptions: if `G` has order `n ≥ k + 2`, is fractional `k`-factor-critical, satisfies
`n ≡ k (mod 2)`, and is not `k`-factor-critical, then there exist a separator `S` of size `s ≥ k`
and an antitone `(s - k + 2)`-part separated complement partition `P` with `(P 1).card ≥ 3`,
`(P i).card ≥ 1`, and `2 * s + 6 ≤ n + k`. -/
theorem exists_separatedPartition_of_not_isKFactorCritical_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hkn : k + 2 ≤ Fintype.card V) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k)) (hnotfc : ¬ G.IsKFactorCritical k) :
    let _ := Classical.decEq V
    ∃ (S : Finset V) (P : Fin (S.card - k + 2) → Finset V),
      k ≤ S.card ∧
      G.IsSeparatedComplementPartition S P ∧
      Antitone (fun i ↦ (P i).card) ∧
      3 ≤ (P 1).card ∧
      (∀ i, 1 ≤ (P i).card) ∧
      2 * S.card + 6 ≤ Fintype.card V + k := by
  classical
  rw [isKFactorCritical_iff_forall_oddComponents_le G (by omega : k < Fintype.card V)] at hnotfc
  push Not at hnotfc
  obtain ⟨S, hSk, hodd_gt⟩ := hnotfc heven
  let H : SimpleGraph (Sᶜ : Set V) := G.induce (Sᶜ : Set V)
  have hverts_eq : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts = (Sᶜ : Set V) := by
    ext v; simp
  have hdel_iso : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe ≃g H :=
    { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [hverts_eq]
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj,
          Subgraph.verts_top, Set.mem_univ, true_and, Equiv.subtypeEquivRight_apply, comap_adj,
          Function.Embedding.coe_subtype, H]
        rw [hverts_eq] at ha hb
        exact ⟨fun h ↦ ⟨ha, hb, h⟩, fun h ↦ h.2.2⟩ }
  have hodd_gt' : S.card - k < H.oddComponents.ncard := by
    rwa [← hdel_iso.oddComponents_ncard_eq]
  have hcomp_sum :
      ∑ C : H.ConnectedComponent, Fintype.card C.supp = Fintype.card V - S.card := by
    have h1 : Fintype.card (Sᶜ : Set V) = ∑ C : H.ConnectedComponent, Fintype.card C.supp := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv H.connectedComponentMk).symm
    simp only [Fintype.card_compl_set, Finset.coe_sort_coe, Fintype.card_coe] at h1
    exact h1.symm
  let OFin : Finset H.ConnectedComponent :=
    Finset.univ.filter fun C : H.ConnectedComponent ↦ Odd (Fintype.card C.supp)
  have hOFin_eq : OFin.card = H.oddComponents.ncard := by
    have hset : (OFin : Set H.ConnectedComponent) = H.oddComponents := by
      ext C
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, OFin,
        oddComponents, Set.mem_ofPred_eq]
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [← Set.ncard_coe_finset, hset]
  have hpar : Even ((Fintype.card V - S.card) + H.oddComponents.ncard) := by
    rw [← hcomp_sum, ← hOFin_eq]
    have hsum_even :
        Even (∑ C : H.ConnectedComponent,
          (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0)) := by
      refine Finset.sum_induction _ (fun x ↦ Even x) (fun _ _ ha hb ↦ ha.add hb) Even.zero
        fun C _ ↦ ?_
      by_cases hC : Odd (Fintype.card C.supp)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hC h]
        exact hC.add_odd odd_one
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC, add_zero]
        exact Nat.not_odd_iff_even.mp hC
    have hsplit :
        ∑ C : H.ConnectedComponent,
          (Fintype.card C.supp + if Odd (Fintype.card C.supp) then 1 else 0) =
        (∑ C : H.ConnectedComponent, Fintype.card C.supp) + OFin.card := by
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, OFin]
    rwa [hsplit] at hsum_even
  have hS_le_V : S.card ≤ Fintype.card V := S.card_le_univ
  have hr_ge : S.card - k + 2 ≤ H.oddComponents.ncard := by
    obtain ⟨m, hm⟩ := heven
    obtain ⟨q, hq⟩ := hpar
    omega
  let r : ℕ := OFin.card
  have hr_ge' : S.card - k + 2 ≤ r := by
    dsimp only [r]; omega
  let eO : Fin r ≃ OFin := OFin.equivFin.symm
  let σ : Equiv.Perm (Fin r) := Tuple.sort fun j : Fin r ↦ Fintype.card (eO j).1.supp
  let Q : Fin r → Finset V := fun m ↦
    Finset.univ.filter fun v : V ↦ ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = (eO (σ m)).1
  have hQ_card : ∀ m : Fin r, (Q m).card = Fintype.card (eO (σ m)).1.supp := by
    intro m
    let emb : (eO (σ m)).1.supp ↪ V :=
      ⟨fun x ↦ x.1.1, fun x y h ↦ Subtype.ext (Subtype.ext h)⟩
    have hfil : Q m = Finset.univ.image emb := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Q, emb]
      exact ⟨fun ⟨hv, hmk⟩ ↦ ⟨⟨⟨v, hv⟩, hmk⟩, rfl⟩,
        fun ⟨⟨⟨v, hv⟩, hmk⟩, h⟩ ↦ h ▸ ⟨hv, hmk⟩⟩
    rw [hfil, Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
  have hQ_mono : Monotone fun m : Fin r ↦ (Q m).card := by
    intro m₁ m₂ hm
    dsimp only
    rw [hQ_card, hQ_card]
    exact Tuple.monotone_sort (fun j : Fin r ↦ Fintype.card (eO j).1.supp) hm
  have hQ_odd : ∀ m : Fin r, Odd (Q m).card := by
    intro m
    rw [hQ_card]
    exact (Finset.mem_filter.mp (eO (σ m)).2).2
  have hQ_pos : ∀ m : Fin r, 1 ≤ (Q m).card := fun m ↦ (hQ_odd m).pos
  have hQ_disjS : ∀ m : Fin r, Disjoint S (Q m) := by
    intro m
    rw [Finset.disjoint_left]
    intro v hvS hvQ
    exact (Finset.mem_filter.mp hvQ).2.1 hvS
  have hQ_pair : Pairwise fun m₁ m₂ : Fin r ↦ Disjoint (Q m₁) (Q m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have heq : eO (σ m₁) = eO (σ m₂) :=
      Subtype.ext ((Finset.mem_filter.mp hv₁).2.2.symm.trans (Finset.mem_filter.mp hv₂).2.2)
    exact hne (σ.injective (eO.injective heq))
  let idx1 : Fin r := ⟨S.card - k, by omega⟩
  have hQ_idx1_ge3 : 3 ≤ (Q idx1).card := by
    by_contra hlt3
    have hidx1_eq1 : (Q idx1).card = 1 := by
      obtain ⟨q, hq⟩ := hQ_odd idx1
      omega
    have hlow_eq1 : ∀ j : Fin (S.card - k + 1), (Q ⟨j.val, by omega⟩).card = 1 := by
      intro j
      have hle := hQ_mono (show (⟨j.val, by omega⟩ : Fin r) ≤ idx1 from
        Fin.mk_le_mk.mpr (by omega))
      have hpos := hQ_pos ⟨j.val, by omega⟩
      dsimp only at hle
      omega
    have hex_iso : ∀ j : Fin (S.card - k + 1), ∃ x : (Sᶜ : Set V),
        x.1 ∈ Q ⟨j.val, by omega⟩ ∧ x ∈ H.isolatedVerts := by
      intro j
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hlow_eq1 j)
      have hvQ : v ∈ Q ⟨j.val, by omega⟩ := by rw [hv]; exact Finset.mem_singleton_self v
      rcases (Finset.mem_filter.mp hvQ).2 with ⟨hvS, hmk⟩
      refine ⟨⟨v, hvS⟩, hvQ, ?_⟩
      rw [mem_isolatedVerts_iff]
      intro y hadj
      have hyQ : y.1 ∈ Q ⟨j.val, by omega⟩ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
          (ConnectedComponent.sound (Adj.reachable hadj.symm)).trans hmk⟩
      rw [hv, Finset.mem_singleton] at hyQ
      have hy_eq : y = ⟨v, hvS⟩ := Subtype.ext hyQ
      exact H.loopless.irrefl ⟨v, hvS⟩ (hy_eq ▸ hadj)
    choose f hfQ hfiso using hex_iso
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      have hdisj := hQ_pair (show (⟨j₁.val, by omega⟩ : Fin r) ≠ ⟨j₂.val, by omega⟩ from
        fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      exact Finset.disjoint_left.mp hdisj (hfQ j₁) (heq ▸ hfQ j₂)
    have hiso_ge : S.card - k + 1 ≤ H.isolatedVertsCard := by
      have himg : Set.range f ⊆ H.isolatedVerts := by
        rintro _ ⟨j, rfl⟩
        exact hfiso j
      have hle := Set.ncard_le_ncard himg (Set.toFinite _)
      rwa [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hfrac_le :=
      (isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le G hkn).mp hfrac S hSk
    change H.isolatedVertsCard ≤ S.card - k at hfrac_le
    omega
  let lowUnion : Finset V :=
    Finset.univ.biUnion fun j : Fin (S.card - k + 1) ↦ Q ⟨j.val, by omega⟩
  let P : Fin (S.card - k + 2) → Finset V :=
    Fin.cases ((Finset.univ \ S) \ lowUnion)
      (Fin.cases (Q idx1) (fun j : Fin (S.card - k) ↦ Q ⟨S.card - k - 1 - j.val, by omega⟩))
  have hP0 : P 0 = (Finset.univ \ S) \ lowUnion := rfl
  have hP1 : P 1 = Q idx1 := rfl
  have hPtail : ∀ j : Fin (S.card - k), P j.succ.succ = Q ⟨S.card - k - 1 - j.val, by omega⟩ :=
    fun _ ↦ rfl
  have hQ_next_sub : Q ⟨S.card - k + 1, by omega⟩ ⊆ P 0 := by
    intro v hv
    rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff]
    refine ⟨⟨Finset.mem_univ v, Finset.disjoint_right.mp (hQ_disjS _) hv⟩, ?_⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, _, hvj⟩
    have hne : (⟨S.card - k + 1, by omega⟩ : Fin r) ≠ ⟨j.val, by omega⟩ := by
      intro h
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    exact Finset.disjoint_left.mp (hQ_pair hne) hv hvj
  have hP0_ge : (Q idx1).card ≤ (P 0).card :=
    (hQ_mono (Fin.mk_le_mk.mpr (by omega))).trans (Finset.card_le_card hQ_next_sub)
  have hP_disj_left : ∀ i : Fin (S.card - k + 2), Disjoint S (P i) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [hP0, Finset.disjoint_left]
      intro v hvS hv0
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv0).1).2 hvS
    | succ i' =>
      induction i' using Fin.cases with
      | zero => exact hQ_disjS idx1
      | succ j => exact hQ_disjS _
  have hP_pair : Pairwise fun i₁ i₂ : Fin (S.card - k + 2) ↦ Disjoint (P i₁) (P i₂) := by
    intro i₁ i₂ hne
    have hdisj_zero : ∀ i' : Fin (S.card - k + 1), Disjoint (P 0) (P i'.succ) := by
      intro i'
      rw [hP0, Finset.disjoint_left]
      intro v hv0 hvi
      refine (Finset.mem_sdiff.mp hv0).2 (Finset.mem_biUnion.mpr ?_)
      induction i' using Fin.cases with
      | zero => exact ⟨⟨S.card - k, by omega⟩, Finset.mem_univ _, hvi⟩
      | succ j => exact ⟨⟨S.card - k - 1 - j.val, by omega⟩, Finset.mem_univ _, hvi⟩
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ i₂' => exact hdisj_zero i₂'
    | succ i₁' =>
      induction i₂ using Fin.cases with
      | zero => exact (hdisj_zero i₁').symm
      | succ i₂' =>
        induction i₁' using Fin.cases with
        | zero =>
          induction i₂' using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j₂ =>
            refine hQ_pair fun h ↦ ?_
            have hv := congrArg Fin.val h
            change S.card - k = S.card - k - 1 - j₂.val at hv
            omega
        | succ j₁ =>
          induction i₂' using Fin.cases with
          | zero =>
            refine hQ_pair fun h ↦ ?_
            have hv := congrArg Fin.val h
            change S.card - k - 1 - j₁.val = S.card - k at hv
            omega
          | succ j₂ =>
            refine hQ_pair fun h ↦ hne ?_
            have hv := congrArg Fin.val h
            change S.card - k - 1 - j₁.val = S.card - k - 1 - j₂.val at hv
            have hj : j₁ = j₂ := Fin.ext (by omega)
            subst hj
            rfl
  have hP_sep : G.IsSeparatedComplementPartition S P := by
    refine ⟨hP_disj_left, hP_pair, ?_, ?_⟩
    · ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        by_cases hvlow : v ∈ lowUnion
        · obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvlow
          by_cases hjk : j.val = S.card - k
          · refine ⟨1, ?_⟩
            rw [hP1]
            have hjeq : (⟨j.val, by omega⟩ : Fin r) = idx1 := Fin.ext hjk
            rwa [hjeq] at hvj
          · let m : Fin (S.card - k) := ⟨S.card - k - 1 - j.val, by omega⟩
            refine ⟨m.succ.succ, ?_⟩
            rw [hPtail]
            have hjeq : (⟨j.val, by omega⟩ : Fin r) = ⟨S.card - k - 1 - m.val, by omega⟩ :=
              Fin.ext (by dsimp [m]; omega)
            rwa [hjeq] at hvj
        · refine ⟨0, ?_⟩
          rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff]
          exact ⟨⟨Finset.mem_univ v, hvS⟩, hvlow⟩
    · intro i₁ i₂ hne u hu v hv hadj
      have huS : u ∉ S := Finset.disjoint_right.mp (hP_disj_left i₁) hu
      have hvS : v ∉ S := Finset.disjoint_right.mp (hP_disj_left i₂) hv
      have hcomp : H.connectedComponentMk ⟨u, huS⟩ = H.connectedComponentMk ⟨v, hvS⟩ :=
        ConnectedComponent.sound (Adj.reachable hadj)
      have hmem_iff : ∀ (i : Fin (S.card - k + 2)) (w : V) (hwS : w ∉ S),
          w ∈ P i → ∀ z : V, (hzS : z ∉ S) →
            H.connectedComponentMk ⟨w, hwS⟩ = H.connectedComponentMk ⟨z, hzS⟩ → z ∈ P i := by
        intro i w hwS hwi z hzS hcz
        induction i using Fin.cases with
        | zero =>
          rw [hP0, Finset.mem_sdiff, Finset.mem_sdiff] at hwi ⊢
          refine ⟨⟨Finset.mem_univ z, hzS⟩, fun hzlow ↦ hwi.2 ?_⟩
          obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzlow
          rcases (Finset.mem_filter.mp hzj).2 with ⟨_, hmkz⟩
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hcz.trans hmkz⟩⟩
        | succ i' =>
          induction i' using Fin.cases with
          | zero =>
            rw [Fin.succ_zero_eq_one, hP1] at hwi ⊢
            rcases (Finset.mem_filter.mp hwi).2 with ⟨_, hmkw⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hcz.symm.trans hmkw⟩
          | succ j =>
            rw [hPtail] at hwi ⊢
            rcases (Finset.mem_filter.mp hwi).2 with ⟨_, hmkw⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hcz.symm.trans hmkw⟩
      have hv_in_i1 : v ∈ P i₁ := hmem_iff i₁ u huS hu v hvS hcomp
      exact Finset.disjoint_left.mp (hP_pair hne) hv_in_i1 hv
  have hP_eq : ∀ i : Fin (S.card - k + 2),
      (P i).card =
        if i.val = 0 then (P 0).card else (Q ⟨S.card - k + 1 - i.val, by omega⟩).card := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i' =>
      induction i' using Fin.cases with
      | zero =>
        rw [Fin.succ_zero_eq_one, hP1]
        rfl
      | succ j =>
        rw [hPtail]
        dsimp
        congr 2
        ext; simp; omega
  have hP_anti : Antitone fun i : Fin (S.card - k + 2) ↦ (P i).card := by
    intro i₁ i₂ hle
    dsimp only
    rw [hP_eq i₁, hP_eq i₂]
    by_cases h1_zero : i₁.val = 0
    · simp only [h1_zero, ↓reduceIte]
      by_cases h2_zero : i₂.val = 0
      · simp [h2_zero]
      · simp only [h2_zero, ↓reduceIte]
        exact (hQ_mono (Fin.mk_le_mk.mpr (by omega))).trans hP0_ge
    · have h2_ne : i₂.val ≠ 0 := by
        have : i₁.val ≤ i₂.val := hle
        omega
      simp only [h1_zero, h2_ne, ↓reduceIte]
      have : i₁.val ≤ i₂.val := hle
      exact hQ_mono (Fin.mk_le_mk.mpr (by omega))
  have hP1_ge3 : 3 ≤ (P 1).card := hQ_idx1_ge3
  have hP_pos : ∀ i : Fin (S.card - k + 2), 1 ≤ (P i).card := by
    intro i
    have hle := hP_anti (Fin.le_last i)
    have hlast : (P (Fin.last (S.card - k + 1))).card = (Q ⟨0, by omega⟩).card := by
      rw [hP_eq (Fin.last (S.card - k + 1))]
      simp only [Fin.val_last, show S.card - k + 1 ≠ 0 by omega, ↓reduceIte]
      congr 1
      ext
      simp only [Nat.sub_self]
    have hq0 := hQ_pos ⟨0, by omega⟩
    dsimp only at hle
    omega
  have hcard_bound : 2 * S.card + 6 ≤ Fintype.card V + k := by
    have htot := hP_sep.card_add_sum_eq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at htot
    simp only [Fin.succ_zero_eq_one] at htot
    have htail_ge : S.card - k ≤ ∑ j : Fin (S.card - k), (P j.succ.succ).card := by
      calc S.card - k = ∑ _ : Fin (S.card - k), 1 := by simp
        _ ≤ ∑ j : Fin (S.card - k), (P j.succ.succ).card :=
            Finset.sum_le_sum fun j _ ↦ hP_pos _
    have h0_ge3 : 3 ≤ (P 0).card := hP1_ge3.trans (hP_anti (Fin.zero_le 1))
    omega
  exact ⟨S, P, hSk, hP_sep, hP_anti, hP1_ge3, hP_pos, hcard_bound⟩

end StructuralReduction

/-! ### Theorem 1.2: Connected Spectral Radius Condition (Jia–Fan–Liu 2026) -/

section MainTheorem12

/-- **Theorem 1.2 (`\label{th:1.2.}`, Jia–Fan–Liu 2026)**: Let `G` be a connected fractional
`k`-factor-critical graph (`k ≥ 1`) of order `n ≥ max { k + 56, 23 * k + 20 }` with
`n ≡ k (mod 2)`. If `ρ(G) ≥ ρ(K_k ∨ (K_{n - k - 3} ∪ K_3))`, then `G` is `k`-factor-critical
unless `G ≃g K_k ∨ (K_{n - k - 3} ∪ K_3)`. -/
theorem isKFactorCritical_or_iso_extremalConnectedCriticalGraph_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hconn : G.Connected) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k))
    (hn : max (k + 56) (23 * k + 20) ≤ Fintype.card V)
    (hspec : (extremalConnectedCriticalGraph (Fintype.card V) k).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    G.IsKFactorCritical k ∨
      Nonempty (G ≃g extremalConnectedCriticalGraph (Fintype.card V) k) := by
  classical
  by_cases hfc : G.IsKFactorCritical k
  · exact Or.inl hfc
  · right
    have hn_56 : k + 56 ≤ Fintype.card V := (le_max_left _ _).trans hn
    obtain ⟨S, P, hs_lo, hP_sep, hP_anti, hP1_ge3, hP_pos, hn_s⟩ :=
      exists_separatedPartition_of_not_isKFactorCritical_connected (by omega) hfrac heven hfc
    let n : ℕ := Fintype.card V
    let s : ℕ := S.card
    let ns : Fin (s - k + 2) → ℕ := fun i ↦ (P i).card
    have hspec' : (extremalConnectedCriticalGraph n k).adjSpectralRadius ≤
        G.adjSpectralRadius := hspec
    have hns_sum : ∑ i : Fin (s - k + 2), ns i + s = n := by
      have h := hP_sep.card_add_sum_eq
      dsimp only [s, ns, n]
      omega
    let e : V ≃ Fin s ⊕ Σ i : Fin (s - k + 2), Fin (ns i) := hP_sep.vertexEquiv
    let H : SimpleGraph V := (joinCliqueUnion s ns).comap e
    have hG_le_H : G ≤ H := hP_sep.le_comap_joinCliqueUnion
    let eIso : H ≃g joinCliqueUnion s ns :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hG_le_G' : G.adjSpectralRadius ≤ (joinCliqueUnion s ns).adjSpectralRadius :=
      (adjSpectralRadius_mono hG_le_H).trans_eq eIso.adjSpectralRadius_eq
    have hG'_le_tri : (joinCliqueUnion s ns).adjSpectralRadius ≤
        (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).adjSpectralRadius :=
      adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle
        (by omega : 1 ≤ s) le_rfl hns_sum hP_anti hP1_ge3 hP_pos
    rcases eq_or_lt_of_le hs_lo with hs_eq_k | hk_lt_s
    · have hs_eq : s = k := hs_eq_k.symm
      have hm_eq : s - k + 2 = 0 + 2 := by omega
      have htri_iso : joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1 ≃g
          extremalConnectedCriticalGraph n k := by
        rw [extremalConnectedCriticalGraph_def, joinCliqueWithTriangle_def,
          joinCliqueWithTriangle_def]
        refine isoJoinCliqueUnionCongr hs_eq hm_eq fun i ↦ ?_
        induction i using Fin.cases with
        | zero =>
          have h0 : finCongr hm_eq 0 = 0 := rfl
          rw [h0, triangleProfile_zero, triangleProfile_zero]
          omega
        | succ i' =>
          induction i' using Fin.cases with
          | zero =>
            have h1 : finCongr hm_eq (Fin.succ 0) = Fin.succ 0 := rfl
            rw [h1]
            change triangleProfile (n - s - (s - k) * 1 - 3) (s - k) 1 1 =
              triangleProfile (n - k - 3) 0 1 1
            rw [triangleProfile_one, triangleProfile_one]
          | succ j =>
            have hj : j.val < s - k := j.isLt
            omega
      have hG_eq_H : G.adjSpectralRadius = H.adjSpectralRadius := by
        have hH_le : H.adjSpectralRadius ≤
            (extremalConnectedCriticalGraph n k).adjSpectralRadius := by
          rw [eIso.adjSpectralRadius_eq]
          exact hG'_le_tri.trans_eq htri_iso.adjSpectralRadius_eq
        exact le_antisymm (adjSpectralRadius_mono hG_le_H) (hH_le.trans hspec')
      have hGH : G = H := (hconn.adjSpectralRadius_eq_iff_eq_of_le_left hG_le_H).mp hG_eq_H
      have e₁ : G ≃g joinCliqueUnion s ns :=
        { toEquiv := e
          map_rel_iff' := by rw [hGH]; exact fun {_ _} ↦ Iff.rfl }
      have hG'_eq_tri : (joinCliqueUnion s ns).adjSpectralRadius =
          (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).adjSpectralRadius :=
        le_antisymm hG'_le_tri ((htri_iso.adjSpectralRadius_eq ▸ hspec').trans hG_le_G')
      have hns_prof := (adjSpectralRadius_joinCliqueUnion_eq_joinCliqueWithTriangle_iff
        (by omega : 1 ≤ s) le_rfl hns_sum hP_anti hP1_ge3 hP_pos).mp hG'_eq_tri
      have hG'_iso_full : joinCliqueUnion s ns ≃g extremalConnectedCriticalGraph n k := by
        refine (isoJoinCliqueUnionCongr (rfl : s = s) rfl fun i ↦ ?_).trans htri_iso
        rw [hns_prof]
        rfl
      exact ⟨e₁.trans hG'_iso_full⟩
    · have hrew : n - s - (s - k) * 1 - 3 = n + k - 2 * s - 3 := by omega
      rw [hrew] at hG'_le_tri
      have hsharp : 2 * s + 7 ≤ n + k ∨ k = 1 ∨ k + 2 ≤ s := by
        by_cases hsk1 : s = k + 1
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (by omega))
      have hlt : (extremalCriticalGraph n s k).adjSpectralRadius <
          (extremalConnectedCriticalGraph n k).adjSpectralRadius :=
        adjSpectralRadius_extremalCriticalGraph_lt_connected hk (by omega) hn_s hsharp
      exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_tri).trans_lt hlt) hspec')

end MainTheorem12

/-! ### Properties and Joint Non-Vacuity Witness for `extremalConnectedCriticalGraph` -/

section ConnectedExtremalProperties

/-- Vertex count of `extremalConnectedCriticalGraph n k` when `n ≥ k + 6`. -/
theorem card_extremalConnectedCriticalGraph_verts {n k : ℕ} (hn : k + 6 ≤ n) :
    Fintype.card (Fin k ⊕ Σ i : Fin (0 + 2), Fin (triangleProfile (n - k - 3) 0 1 i)) = n := by
  rw [card_joinCliqueWithTriangle_verts]
  omega

/-- `extremalConnectedCriticalGraph n k` is connected for `k ≥ 1`. -/
theorem connected_extremalConnectedCriticalGraph {n k : ℕ} (hk : 1 ≤ k) :
    (extremalConnectedCriticalGraph n k).Connected :=
  connected_joinCliqueUnion hk _

/-- `extremalConnectedCriticalGraph n k` is not `k`-factor-critical when `n ≥ k + 6` and
`n - k` is even. -/
theorem not_isKFactorCritical_extremalConnectedCriticalGraph {n k : ℕ}
    (hn : k + 6 ≤ n) (heven : Even (n - k)) :
    ¬ (extremalConnectedCriticalGraph n k).IsKFactorCritical k := by
  intro hfc
  let G := extremalConnectedCriticalGraph n k
  let V := Fin k ⊕ Σ i : Fin (0 + 2), Fin (triangleProfile (n - k - 3) 0 1 i)
  have hcard : Fintype.card V = n := card_extremalConnectedCriticalGraph_verts hn
  have hkn_V : k < Fintype.card V := by omega
  have hfav := (isKFactorCritical_iff_forall_oddComponents_le G hkn_V).mp hfc
  let S : Finset V := Finset.univ.image Sum.inl
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hodd_le := hfav.2 S (by omega)
  let K := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  let H := K.coe
  change H.oddComponents.ncard ≤ S.card - k at hodd_le
  have htri_pos : ∀ i : Fin (0 + 2), 0 < triangleProfile (n - k - 3) 0 1 i := by
    rintro ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, triangleProfile_zero]; omega
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, triangleProfile_one]; omega
    · omega
  let compOf : Fin 2 → H.ConnectedComponent := fun i ↦
    H.connectedComponentMk ⟨.inr ⟨i, ⟨0, htri_pos i⟩⟩, by simp [K, S]⟩
  have hcomp_inj : Function.Injective compOf := by
    intro i₁ i₂ heq
    obtain ⟨w⟩ := ConnectedComponent.eq.mp heq
    have hwalk : ∀ {a b : K.verts}, H.Walk a b → ∀ {i₁ i₂ x₁ x₂},
        a.1 = (Sum.inr ⟨i₁, x₁⟩ : V) → b.1 = (Sum.inr ⟨i₂, x₂⟩ : V) → i₁ = i₂ := by
      intro a b p
      induction p with
      | nil =>
        intro i₁ i₂ x₁ x₂ ha hb
        rw [ha] at hb
        exact congrArg Sigma.fst (Sum.inr.inj hb)
      | @cons a b c hab _ ih =>
        intro i₁ i₂ x₁ x₂ ha hc
        rcases b with ⟨vb | ⟨ib, xb⟩, hvb⟩
        · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
            Set.mem_univ, true_and, Finset.mem_coe, S] at hvb
          exact absurd (Finset.mem_image.mpr ⟨vb, Finset.mem_univ vb, rfl⟩) hvb
        · have hadj : G.Adj a.1 (.inr ⟨ib, xb⟩) := hab.2.2
          rw [ha] at hadj
          exact hadj.2.trans (ih rfl hc)
    exact hwalk w rfl rfl
  have hcomp_odd : ∀ i : Fin 2, compOf i ∈ H.oddComponents := by
    intro i
    simp only [oddComponents, Set.mem_ofPred_eq]
    have hsupp : (compOf i).supp =
        {x : K.verts | ∃ y : Fin (triangleProfile (n - k - 3) 0 1 i),
          x.1 = (Sum.inr ⟨i, y⟩ : V)} := by
      ext ⟨v, hv⟩
      simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq,
        compOf]
      constructor
      · intro hreach
        obtain ⟨p⟩ := hreach
        have hsame : ∀ {a b : K.verts}, H.Walk a b → ∀ {i₀ x₀},
            a.1 = (Sum.inr ⟨i₀, x₀⟩ : V) → ∃ y, b.1 = (Sum.inr ⟨i₀, y⟩ : V) := by
          intro a b q
          induction q with
          | nil => intro i₀ x₀ ha; exact ⟨x₀, ha⟩
          | @cons a b c hab _ ih =>
            intro i₀ x₀ ha
            rcases b with ⟨vb | ⟨ib, xb⟩, hvb⟩
            · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
                Set.mem_univ, true_and, Finset.mem_coe, S] at hvb
              exact absurd (Finset.mem_image.mpr ⟨vb, Finset.mem_univ vb, rfl⟩) hvb
            · have hadj : G.Adj a.1 (.inr ⟨ib, xb⟩) := hab.2.2
              rw [ha] at hadj
              obtain ⟨rfl⟩ := hadj.2
              exact ih rfl
        exact hsame p.reverse rfl
      · rintro ⟨y, rfl⟩
        rcases eq_or_ne (⟨0, htri_pos i⟩ : Fin (triangleProfile (n - k - 3) 0 1 i)) y with
          h0y | hne
        · have hsub_eq : (⟨.inr ⟨i, ⟨0, htri_pos i⟩⟩, by simp [K, S]⟩ : K.verts) =
              ⟨.inr ⟨i, y⟩, hv⟩ := by
            ext
            exact congrArg (fun z ↦ (Sum.inr ⟨i, z⟩ : V)) h0y
          rw [hsub_eq]
        · refine Adj.reachable ?_
          change K.Adj (.inr ⟨i, y⟩) (.inr ⟨i, ⟨0, htri_pos i⟩⟩)
          simp only [K, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
            Set.mem_univ, true_and, Finset.mem_coe, S]
          refine ⟨by simp, by simp, ?_⟩
          simp [G, joinCliqueWithTriangle_def, hne.symm]
    have hcard_supp : (compOf i).supp.ncard = triangleProfile (n - k - 3) 0 1 i := by
      rw [hsupp]
      let emb : Fin (triangleProfile (n - k - 3) 0 1 i) ↪ K.verts :=
        ⟨fun y ↦ ⟨.inr ⟨i, y⟩, by simp [K, S]⟩, fun y₁ y₂ h ↦ by
          have h' := Sum.inr.inj (Subtype.mk.inj h)
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
      have hrange : Set.range emb =
          {x : K.verts | ∃ y : Fin (triangleProfile (n - k - 3) 0 1 i),
            x.1 = (Sum.inr ⟨i, y⟩ : V)} := by
        ext ⟨v, hv⟩
        simp only [Set.mem_range, emb, Set.mem_ofPred_eq]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (congrArg Subtype.val hy).symm⟩,
          fun ⟨y, h⟩ ↦ ⟨y, by subst h; rfl⟩⟩
      rw [← hrange, Set.ncard_range_of_injective emb.injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    rw [hcard_supp]
    rcases i with ⟨_ | _ | j, hj⟩
    · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, triangleProfile_zero]
      obtain ⟨m, hm⟩ := heven
      refine ⟨m - 2, ?_⟩
      omega
    · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, triangleProfile_one]
      exact ⟨1, rfl⟩
    · omega
  have hge : 2 ≤ H.oddComponents.ncard := by
    have himg : Set.range compOf ⊆ H.oddComponents := by
      rintro _ ⟨i, rfl⟩
      exact hcomp_odd i
    have hle := Set.ncard_le_ncard himg (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hcomp_inj, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
  omega

/-- `extremalConnectedCriticalGraph n k` is fractional `k`-factor-critical for `n ≥ k + 6`. -/
theorem isFractionalKFactorCritical_extremalConnectedCriticalGraph {n k : ℕ}
    (hn : k + 6 ≤ n) :
    (extremalConnectedCriticalGraph n k).IsFractionalKFactorCritical k := by
  let G := extremalConnectedCriticalGraph n k
  let V := Fin k ⊕ Σ i : Fin (0 + 2), Fin (triangleProfile (n - k - 3) 0 1 i)
  have hcard : Fintype.card V = n := card_extremalConnectedCriticalGraph_verts hn
  have hkn2 : k + 2 ≤ Fintype.card V := by omega
  rw [isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le G hkn2]
  intro S hS
  classical
  have hleft_sub : (Finset.univ.image (Sum.inl : Fin k → V)) ⊆ S ∨
      ∃ u : Fin k, (Sum.inl u) ∉ S := by
    by_cases hsub : (Finset.univ.image (Sum.inl : Fin k → V)) ⊆ S
    · exact Or.inl hsub
    · obtain ⟨x, hx_img, hxS⟩ := Finset.not_subset.mp hsub
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx_img
      exact Or.inr ⟨u, hxS⟩
  rcases hleft_sub with hsub | ⟨u₀, hu₀⟩
  · let I : Finset V := Finset.univ.filter fun v : V ↦
      v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w
    have hI_card : (G.induce (Sᶜ : Set V)).isolatedVertsCard = I.card := by
      have hset : Subtype.val '' (G.induce (Sᶜ : Set V)).isolatedVerts = (I : Set V) := by
        ext v
        simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj,
          Function.Embedding.coe_subtype, Subtype.forall, Set.mem_compl_iff, Subtype.exists,
          exists_and_right, exists_eq_right, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, I]
        exact ⟨fun ⟨hvS, hw⟩ ↦ ⟨hvS, fun w hwS ↦ hw w hwS⟩,
          fun ⟨hvS, hw⟩ ↦ ⟨hvS, fun w hwS ↦ hw w hwS⟩⟩
      rw [isolatedVertsCard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective, hset,
        Set.ncard_coe_finset]
    by_cases hS_big : k + 2 ≤ S.card
    · have hI_inj : Set.InjOn (fun v : V ↦ match v with
          | .inl _ => (0 : Fin 2)
          | .inr ⟨i, _⟩ => i) (I : Set V) := by
        rintro (u₁ | ⟨i₁, y₁⟩) hv₁ (u₂ | ⟨i₂, y₂⟩) hv₂ heq
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, rfl⟩)) hv₁.1
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, rfl⟩)) hv₁.1
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₂
          exact absurd (hsub (Finset.mem_image.mpr ⟨u₂, Finset.mem_univ u₂, rfl⟩)) hv₂.1
        · dsimp only at heq
          subst heq
          by_cases hy : y₁ = y₂
          · subst hy; rfl
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I] at hv₁ hv₂
            exact absurd (by simp [G, joinCliqueWithTriangle_def, hy]) (hv₁.2 _ hv₂.1)
      have hI_le : I.card ≤ 2 := by
        have hle := Finset.card_le_card_of_injOn
          (fun v : V ↦ match v with | .inl _ => (0 : Fin 2) | .inr ⟨i, _⟩ => i)
          (fun _ _ ↦ Finset.mem_univ _) hI_inj
        simpa using hle
      omega
    · have hI_empty : I = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hvI
        have hvS : v ∉ S := (Finset.mem_filter.mp hvI).2.1
        have hvnadj : ∀ w : V, w ∉ S → ¬ G.Adj v w := (Finset.mem_filter.mp hvI).2.2
        rcases v with u | ⟨i, y⟩
        · exact hvS (hsub (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩))
        · have htri_3 : 3 ≤ triangleProfile (n - k - 3) 0 1 i := by
            rcases i with ⟨_ | _ | j, hj⟩
            · rw [show (⟨0, hj⟩ : Fin 2) = 0 from rfl, triangleProfile_zero]; omega
            · rw [show (⟨1, hj⟩ : Fin 2) = 1 from rfl, triangleProfile_one]
            · omega
          let B : Finset (Fin (triangleProfile (n - k - 3) 0 1 i)) :=
            Finset.univ.filter fun z ↦ (Sum.inr ⟨i, z⟩ : V) ∈ S
          have hB_sub : B.image (fun z ↦ (Sum.inr ⟨i, z⟩ : V)) ⊆
              S \ Finset.univ.image (Sum.inl : Fin k → V) := by
            intro w hw
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).2, by simp⟩
          have hB_card : B.card ≤ 1 := by
            have hle := Finset.card_le_card hB_sub
            rw [Finset.card_image_of_injective _ (fun z₁ z₂ h ↦
                eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2),
              Finset.card_sdiff_of_subset hsub,
              Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
              Fintype.card_fin] at hle
            omega
          have hlt : (insert y B).card <
              (Finset.univ : Finset (Fin (triangleProfile (n - k - 3) 0 1 i))).card := by
            have h1 := Finset.card_insert_le y B
            rw [Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨z, hz⟩ := Finset.not_subset.mp fun hsub_u ↦
            not_le_of_gt hlt (Finset.card_le_card hsub_u)
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, not_or,
            B] at hz
          have hadj : G.Adj (.inr ⟨i, y⟩) (.inr ⟨i, z⟩) := by
            simp [G, joinCliqueWithTriangle_def, Ne.symm hz.1]
          exact hvnadj (.inr ⟨i, z⟩) hz.2 hadj
      rw [hI_card, hI_empty, Finset.card_empty]
      exact Nat.zero_le _
  · by_cases hex_right : ∃ w : Σ i : Fin (0 + 2), Fin (triangleProfile (n - k - 3) 0 1 i),
        (Sum.inr w : V) ∉ S
    · obtain ⟨w₀, hw₀⟩ := hex_right
      have hiso0 : (G.induce (Sᶜ : Set V)).isolatedVertsCard = 0 := by
        rw [isolatedVertsCard_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext ⟨v, hv⟩
        simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
          Subtype.forall, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
          not_not]
        rcases v with u | w
        · exact ⟨.inr w₀, hw₀, by simp [G, joinCliqueWithTriangle_def]⟩
        · exact ⟨.inl u₀, hu₀, by simp [G, joinCliqueWithTriangle_def]⟩
      omega
    · push Not at hex_right
      by_cases hcompl1 : (Finset.univ \ S).card ≤ 1
      · have hiso_le1 : (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ 1 := by
          calc (G.induce (Sᶜ : Set V)).isolatedVertsCard
              = (Subtype.val '' (G.induce (Sᶜ : Set V)).isolatedVerts).ncard := by
                rw [isolatedVertsCard_def, Set.ncard_image_of_injective _ Subtype.val_injective]
            _ ≤ ((Finset.univ \ S : Finset V) : Set V).ncard := by
                refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
                rcases hv with ⟨⟨v, hvS⟩, _, rfl⟩
                exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
            _ = (Finset.univ \ S).card := Set.ncard_coe_finset _
            _ ≤ 1 := hcompl1
        have hS_le_n : S.card ≤ n := by
          have h := Finset.card_le_univ S
          change S.card ≤ Fintype.card V at h
          omega
        have hcompl_eq : (Finset.univ \ S).card = n - S.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard]
        omega
      · obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
        rw [Finset.mem_sdiff] at hv₁ hv₂
        have hadj12 : G.Adj v₁ v₂ := by
          rcases v₁ with u₁ | w₁
          · rcases v₂ with u₂ | w₂
            · suffices u₁ ≠ u₂ by simpa [G]
              exact fun h ↦ hvne (congrArg Sum.inl h)
            · exact absurd (hex_right w₂) hv₂.2
          · exact absurd (hex_right w₁) hv₁.2
        have hiso0 : (G.induce (Sᶜ : Set V)).isolatedVertsCard = 0 := by
          rw [isolatedVertsCard_def, Set.ncard_eq_zero (Set.toFinite _)]
          ext ⟨v, hvS⟩
          simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
            Subtype.forall, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
            not_not]
          by_cases hv1 : v = v₁
          · exact ⟨v₂, hv₂.2, hv1 ▸ hadj12⟩
          · refine ⟨v₁, hv₁.2, ?_⟩
            rcases v with u | w
            · rcases v₁ with u₁ | w₁
              · suffices u ≠ u₁ by simpa [G]
                exact fun h ↦ hv1 (congrArg Sum.inl h)
              · exact absurd (hex_right w₁) hv₁.2
            · exact absurd (hex_right w) hvS
        omega

/-- Joint non-vacuity witness for **Theorem 1.2**: for `n = 57`, `k = 1`, the extremal graph
`G = extremalConnectedCriticalGraph 57 1` satisfies every hypothesis of Theorem 1.2 (connected,
fractional `1`-factor-critical, `n - 1 = 56` even, `57 ≥ max { 57, 43 }`, and
`ρ(G) ≥ ρ(K_1 ∨ (K_{53} ∪ K_3))`) while failing `IsKFactorCritical 1`. -/
theorem theorem_1_2_extremal_witness :
    let V := Fin 1 ⊕ Σ i : Fin (0 + 2), Fin (triangleProfile (57 - 1 - 3) 0 1 i)
    let G : SimpleGraph V := extremalConnectedCriticalGraph 57 1
    G.Connected ∧
    G.IsFractionalKFactorCritical 1 ∧
    Even (Fintype.card V - 1) ∧
    max (1 + 56) (23 * 1 + 20) ≤ Fintype.card V ∧
    (extremalConnectedCriticalGraph (Fintype.card V) 1).adjSpectralRadius ≤
      G.adjSpectralRadius ∧
    ¬ G.IsKFactorCritical 1 := by
  dsimp only
  have hcard : Fintype.card (Fin 1 ⊕ Σ i : Fin (0 + 2),
      Fin (triangleProfile (57 - 1 - 3) 0 1 i)) = 57 :=
    card_extremalConnectedCriticalGraph_verts (by omega)
  refine ⟨connected_extremalConnectedCriticalGraph (by omega),
    isFractionalKFactorCritical_extremalConnectedCriticalGraph (by omega),
    ?_, ?_, ?_,
    not_isKFactorCritical_extremalConnectedCriticalGraph (by omega) ⟨28, by omega⟩⟩
  · rw [hcard]; exact ⟨28, by omega⟩
  · rw [hcard]; omega
  · rw [hcard]

end ConnectedExtremalProperties

end Papers.arxiv_2605_27173
