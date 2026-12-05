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

public import Papers.arxiv_2605_27173.FanLinSpectrum
public import Papers.arxiv_2605_27173.SizeCriticality

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd-Component Partition and Case 3 Spectral Inequality for Theorem 1.5 (Fan–Lin)

This module formalizes two ingredients supporting **Theorem 1.5** (`\label{th:1.5.}`, Fan and Lin
2026) as cited in Zhong and Lu (`arXiv:2605.27173`, Section 1):

- `exists_separatedPartition_of_connected_not_isKFactorCritical`: general odd-component separated
  partition reduction for any non-$k$-factor-critical finite simple graph of order $n > k$ with
  $n \equiv k \pmod{2}$, producing a separator $S$ of size $s \ge k$ and an antitone
  $(s - k + 2)$-part separated complement partition $P$ with $|P_i| \ge 1$ and $2s + 2 \le n + k$.
- `adjSpectralRadius_fanLin_caseThree_lt`: Case 3 ($k + 1 \le s \le \delta - 1$) spectral radius
  inequality showing
  $$\rho(K_s \vee (K_{n - s - (s - k + 1)(\delta + 1 - s)} \cup (s - k + 1)K_{\delta + 1 - s}))
    < \rho(K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1)K_1))$$
  whenever $k \ge 1$, $k + 1 \le s$, $s + 1 \le \delta$, and
  $n \ge \delta(\delta - k)^2 + \delta - 1$.

## Main declarations

- `exists_separatedPartition_of_connected_not_isKFactorCritical`
- `adjSpectralRadius_fanLin_caseThree_lt`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1 (`\label{th:1.5.}`, Fan and Lin [BY]): Case 3 separated-partition reduction and
  spectral radius bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Odd-Component Separated Partition Reduction -/

section StructuralReduction

/-- Odd-component separated complement partition reduction without fractional-matching
assumptions: if `G` has order `n > k`, satisfies `n ≡ k (mod 2)`, and is not `k`-factor-critical,
then there exist a separator `S` of size `s ≥ k` and an antitone `(s - k + 2)`-part separated
complement partition `P` with `(P i).card ≥ 1` for all `i` and `2 * s + 2 ≤ n + k`. -/
theorem exists_separatedPartition_of_connected_not_isKFactorCritical
    {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hkn : k < Fintype.card V) (heven : Even (Fintype.card V - k))
    (hnotfc : ¬ G.IsKFactorCritical k) :
    let _ := Classical.decEq V
    ∃ (S : Finset V) (P : Fin (S.card - k + 2) → Finset V),
      k ≤ S.card ∧
      G.IsSeparatedComplementPartition S P ∧
      Antitone (fun i ↦ (P i).card) ∧
      (∀ i, 1 ≤ (P i).card) ∧
      2 * S.card + 2 ≤ Fintype.card V + k := by
  classical
  rw [isKFactorCritical_iff_forall_oddComponents_le G hkn] at hnotfc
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
  let lowUnion : Finset V :=
    Finset.univ.biUnion fun j : Fin (S.card - k + 1) ↦ Q ⟨j.val, by omega⟩
  let P : Fin (S.card - k + 2) → Finset V :=
    Fin.cases ((Finset.univ \ S) \ lowUnion)
      (fun j : Fin (S.card - k + 1) ↦ Q ⟨S.card - k - j.val, by omega⟩)
  have hP0 : P 0 = (Finset.univ \ S) \ lowUnion := rfl
  have hPsucc : ∀ j : Fin (S.card - k + 1), P j.succ = Q ⟨S.card - k - j.val, by omega⟩ :=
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
  have hP_disj_left : ∀ i : Fin (S.card - k + 2), Disjoint S (P i) := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [hP0, Finset.disjoint_left]
      intro v hvS hv0
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv0).1).2 hvS
    | succ j => exact hQ_disjS _
  have hP_pair : Pairwise fun i₁ i₂ : Fin (S.card - k + 2) ↦ Disjoint (P i₁) (P i₂) := by
    intro i₁ i₂ hne
    have hdisj_zero : ∀ j : Fin (S.card - k + 1), Disjoint (P 0) (P j.succ) := by
      intro j
      rw [hP0, Finset.disjoint_left]
      intro v hv0 hvi
      exact (Finset.mem_sdiff.mp hv0).2
        (Finset.mem_biUnion.mpr ⟨⟨S.card - k - j.val, by omega⟩, Finset.mem_univ _, hvi⟩)
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j₂ => exact hdisj_zero j₂
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero => exact (hdisj_zero j₁).symm
      | succ j₂ =>
        refine hQ_pair fun h ↦ hne ?_
        have hv := congrArg Fin.val h
        change S.card - k - j₁.val = S.card - k - j₂.val at hv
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
          let m : Fin (S.card - k + 1) := ⟨S.card - k - j.val, by omega⟩
          refine ⟨m.succ, ?_⟩
          rw [hPsucc]
          have hjeq : (⟨j.val, by omega⟩ : Fin r) = ⟨S.card - k - m.val, by omega⟩ :=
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
        | succ j =>
          rw [hPsucc] at hwi ⊢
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
    | succ j =>
      rw [hPsucc]
      dsimp
      congr 2
      ext; simp
  have hP_anti : Antitone fun i : Fin (S.card - k + 2) ↦ (P i).card := by
    intro i₁ i₂ hle
    dsimp only
    rw [hP_eq i₁, hP_eq i₂]
    by_cases h1_zero : i₁.val = 0
    · simp only [h1_zero, ↓reduceIte]
      by_cases h2_zero : i₂.val = 0
      · simp [h2_zero]
      · simp only [h2_zero, ↓reduceIte]
        exact (hQ_mono (Fin.mk_le_mk.mpr (by omega))).trans (Finset.card_le_card hQ_next_sub)
    · have h2_ne : i₂.val ≠ 0 := by
        have : i₁.val ≤ i₂.val := hle
        omega
      simp only [h1_zero, h2_ne, ↓reduceIte]
      have : i₁.val ≤ i₂.val := hle
      exact hQ_mono (Fin.mk_le_mk.mpr (by omega))
  have hP_pos : ∀ i : Fin (S.card - k + 2), 1 ≤ (P i).card := by
    intro i
    induction i using Fin.cases with
    | zero => exact (hQ_pos ⟨S.card - k + 1, by omega⟩).trans (Finset.card_le_card hQ_next_sub)
    | succ j => exact hQ_pos _
  have hcard_bound : 2 * S.card + 2 ≤ Fintype.card V + k := by
    have htot := hP_sep.card_add_sum_eq
    have hsum_ge : S.card - k + 2 ≤ ∑ i : Fin (S.card - k + 2), (P i).card := by
      calc S.card - k + 2 = ∑ _ : Fin (S.card - k + 2), 1 := by simp
        _ ≤ ∑ i : Fin (S.card - k + 2), (P i).card := Finset.sum_le_sum fun i _ ↦ hP_pos i
    omega
  exact ⟨S, P, hSk, hP_sep, hP_anti, hP_pos, hcard_bound⟩

end StructuralReduction

/-! ### Case 3 (`k + 1 ≤ s ≤ δ - 1`) Spectral Radius Bound for Theorem 1.5 -/

section FanLinCaseThree

private lemma fanLin_caseThree_nat_bounds {n δ k s : ℕ} (hk : 1 ≤ k) (hs_lo : k + 1 ≤ s)
    (hs_hi : s + 1 ≤ δ)
    (hn_quad : (δ : ℝ) * ((δ - k : ℕ) : ℝ) ^ 2 + (δ : ℝ) - 1 ≤ (n : ℝ)) :
    (s - k + 1) * (δ + 1 - s) + (δ - s) + (δ - k) * δ + 1 ≤ n ∧
      δ - k + 2 ≤ (s - k + 1) * (δ + 1 - s) ∧
      (s - k + 1) * (δ + 1 - s) * s * (s + 1) <
        (n - (s - k + 1) * (δ + 1 - s) + 1) *
          (n - (s - k + 1) * (δ + 1 - s) - δ + s) := by
  let u : ℕ := s - k
  let v : ℕ := δ - s
  let d : ℕ := δ - k
  let b : ℕ := s - k + 1
  let p : ℕ := δ + 1 - s
  have hu : 1 ≤ u := by omega
  have hv : 1 ≤ v := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_δ : d + 1 ≤ δ := by omega
  have hn_nat : δ * d ^ 2 + δ - 1 ≤ n := by
    have hcast : ((δ * d ^ 2 + δ - 1 : ℕ) : ℝ) = (δ : ℝ) * (d : ℝ) ^ 2 + (δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    exact_mod_cast hcast.le.trans hn_quad
  have hbp_le_d2 : b * p ≤ d ^ 2 := by
    have h4 : 4 * (b * p) ≤ (b + p) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((b : ℤ) - (p : ℤ))]
    have hbp_sum : b + p = d + 2 := by omega
    have hd_sq : (d + 2) ^ 2 ≤ 4 * d ^ 2 := by
      zify
      nlinarith [show (2 : ℤ) ≤ (d : ℤ) from by exact_mod_cast hd2]
    rw [hbp_sum] at h4
    omega
  have hmain : b * p + v + d * δ + 1 ≤ n := by
    by_cases hd_eq2 : d = 2
    · have hb2 : b = 2 := by omega
      have hp2 : p = 2 := by omega
      have hbp4 : b * p = 4 := by rw [hb2, hp2]
      have hd2_mul : d * δ = 2 * δ := by rw [hd_eq2]
      have h5δ : δ * 4 + δ - 1 ≤ n := by simpa [hd_eq2] using hn_nat
      omega
    · have hd3 : 3 ≤ d := by omega
      have hv_le : v ≤ d - 1 := by omega
      zify [show 1 ≤ δ * d ^ 2 + δ by nlinarith, show 1 ≤ d by omega]
        at hn_nat hbp_le_d2 hd_δ hd3 hv_le ⊢
      have h1 : (d : ℤ) ^ 2 + (d : ℤ) + (d : ℤ) * (δ : ℤ) < (δ : ℤ) * (d : ℤ) ^ 2 + (δ : ℤ) := by
        have hpos_f : 0 ≤ (d : ℤ) ^ 2 - (d : ℤ) + 1 := by nlinarith
        have hmul_δ : ((d : ℤ) + 1) * ((d : ℤ) ^ 2 - (d : ℤ) + 1) ≤
            (δ : ℤ) * ((d : ℤ) ^ 2 - (d : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos_f
        have hdiff_pos : 0 < (d : ℤ) * ((d : ℤ) ^ 2 - (d : ℤ) - 1) :=
          mul_pos (by linarith) (by nlinarith)
        nlinarith
      nlinarith
  have hd2_bp : d + 2 ≤ b * p := by
    have huv_pos : 1 ≤ u * v := Nat.mul_pos hu hv
    have hb_eq : b = u + 1 := by omega
    have hp_eq : p = v + 1 := by omega
    have hmul : b * p = u * v + u + v + 1 := by rw [hb_eq, hp_eq]; ring
    omega
  have hquad_prod : b * p * s * (s + 1) < (n - b * p + 1) * (n - b * p - δ + s) := by
    have hss_lt : s * (s + 1) < δ * δ := by
      have h1 : s * (s + 1) ≤ (δ - 1) * δ := Nat.mul_le_mul (by omega) hs_hi
      have h2 : (δ - 1) * δ < δ * δ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      exact lt_of_le_of_lt h1 h2
    have hbp_ss_lt : b * p * (s * (s + 1)) < (d * δ) * (d * δ) := by
      have hd2_pos : 0 < d ^ 2 := by positivity
      have hstep1 : b * p * (s * (s + 1)) ≤ d ^ 2 * (s * (s + 1)) :=
        Nat.mul_le_mul_right _ hbp_le_d2
      have hstep2 : d ^ 2 * (s * (s + 1)) < d ^ 2 * (δ * δ) :=
        Nat.mul_lt_mul_of_pos_left hss_lt hd2_pos
      have hstep3 : d ^ 2 * (δ * δ) = (d * δ) * (d * δ) := by ring
      omega
    have hdδ_lt1 : d * δ < n - b * p - δ + s := by omega
    have hdδ_lt2 : d * δ < n - b * p + 1 := by omega
    have hmul_rhs : d * δ * (d * δ) ≤ (n - b * p + 1) * (n - b * p - δ + s) :=
      Nat.mul_le_mul hdδ_lt2.le hdδ_lt1.le
    rw [mul_assoc]
    exact hbp_ss_lt.trans_le hmul_rhs
  exact ⟨hmain, hd2_bp, hquad_prod⟩

private lemma fanLin_caseThree_rat_split {s a m : ℝ} (hs1 : s + 1 ≠ 0) (hm : a + s + 1 = m) :
    s + a * s / (s + 1) = m - m / (s + 1) := by
  have ha : a = m - s - 1 := by linarith
  rw [ha]
  field_simp [hs1]
  ring

/-- **Case 3 (`k + 1 ≤ s ≤ δ - 1`) spectral inequality for Theorem 1.5 (Fan and Lin [BY])**:
when `k ≥ 1`, `k + 1 ≤ s`, `s + 1 ≤ δ`, and `n ≥ δ * (δ - k)^2 + δ - 1`,
`ρ(K_s ∨ (K_{n - s - (s - k + 1)(δ + 1 - s)} ∪ (s - k + 1)K_{δ + 1 - s})) <`
`ρ(extremalFanLinGraph n δ k)`. -/
theorem adjSpectralRadius_fanLin_caseThree_lt {n δ k s : ℕ}
    (hk : 1 ≤ k) (hs_lo : k + 1 ≤ s) (hs_hi : s + 1 ≤ δ)
    (hn_quad : (δ : ℝ) * ((δ - k : ℕ) : ℝ) ^ 2 + (δ : ℝ) - 1 ≤ (n : ℝ)) :
    (extremalJoinClique s (n - s - (s - k + 1) * (δ + 1 - s))
        (s - k + 1) (δ + 1 - s)).adjSpectralRadius <
      (extremalFanLinGraph n δ k).adjSpectralRadius := by
  obtain ⟨hmain, hbp_lo, hquad_prod⟩ := fanLin_caseThree_nat_bounds hk hs_lo hs_hi hn_quad
  obtain ⟨a, ha_def⟩ : ∃ a, a = n - s - (s - k + 1) * (δ + 1 - s) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = s - k + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p, p = δ + 1 - s := ⟨_, rfl⟩
  have hbp : b * p = (s - k + 1) * (δ + 1 - s) := by rw [hb_def, hp_def]
  rw [← ha_def, ← hb_def, ← hp_def, ← adjSpectralRadius_joinCliqueUnion_fanLin_eq s a b p]
  set ns : Fin (b + 1) → ℕ := fanLinProfile a b p with hns_def
  let G := joinCliqueUnion s ns
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = G.adjSpectralRadius := ⟨_, rfl⟩
  obtain ⟨y, hy_def⟩ : ∃ y, y = perronLeftVal s ns := ⟨_, rfl⟩
  obtain ⟨x0, hx0_def⟩ : ∃ x0, x0 = perronRightVal s ns 0 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have hb1 : 1 ≤ b := by omega
  have hp2 : 2 ≤ p := by omega
  have h2δ_le : 2 * δ ≤ (δ - k) * δ := Nat.mul_le_mul_right δ (by omega)
  have ha1 : 1 ≤ a := by omega
  have hns0_nat : ns 0 = a := by rw [hns_def]; exact fanLinProfile_zero a b p
  have hnsj_nat : ∀ j : Fin b, ns j.succ = p := fun j ↦ by
    rw [hns_def]; exact fanLinProfile_succ a b p j
  have hρ_lt : ρ < ((n - b * p : ℕ) : ℝ) := by
    by_contra hge
    push Not at hge
    have hρ_ge : ((n - b * p : ℕ) : ℝ) ≤ ρ := hge
    have hsum : 1 ≤ ∑ i : Fin (b + 1), ns i := by
      rw [hns_def, sum_fanLinProfile]; omega
    have hy_pos : 0 < y := hy_def ▸ perronLeftVal_pos hs1 hsum
    have heq_l : ρ * y = ((s : ℝ) - 1) * y +
        ∑ i : Fin (b + 1), (ns i : ℝ) * perronRightVal s ns i := by
      rw [hρ_def, hy_def]
      exact perron_joinCliqueUnion_eq_left hs1 hsum
    have heq_0 : ρ * x0 = (s : ℝ) * y + ((ns 0 : ℝ) - 1) * x0 := by
      rw [hρ_def, hy_def, hx0_def]
      exact perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs1 (i := 0) (by omega)
    let D : ℝ := ((n - b * p - δ + s : ℕ) : ℝ)
    have hρ_a1_ge : (s : ℝ) + 1 ≤ ρ - ((a : ℝ) - 1) := by
      have ha_eq : (a : ℝ) - 1 = ((n - b * p : ℕ) : ℝ) - (s : ℝ) - 1 := by
        have ha_nat : a + s = n - b * p := by omega
        have hcast := congrArg (Nat.cast : ℕ → ℝ) ha_nat
        push_cast at hcast
        linarith
      linarith
    have hρ_p1_ge : D ≤ ρ - ((p : ℝ) - 1) := by
      have hp_eq : (p : ℝ) - 1 = ((n - b * p : ℕ) : ℝ) - D := by
        have hp_nat : (n - b * p - δ + s) + (p - 1) = n - b * p := by omega
        have hcast := congrArg (Nat.cast : ℕ → ℝ) hp_nat
        rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hcast
        dsimp [D]
        linarith
      linarith
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hden_pos : (0 : ℝ) < D := by
      have : (1 : ℝ) ≤ ((n - b * p - δ + s : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n - b * p - δ + s)
      dsimp [D]
      linarith
    have hx0_le : x0 ≤ (s : ℝ) * y / ((s : ℝ) + 1) := by
      have hns0 : (ns 0 : ℝ) = (a : ℝ) := by exact_mod_cast hns0_nat
      rw [hns0] at heq_0
      have hx0_pos : 0 < x0 := hx0_def ▸ perronRightVal_pos hs1 (by omega)
      rw [le_div_iff₀ hs1_pos]
      have h1 : x0 * ((s : ℝ) + 1) ≤ x0 * (ρ - ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hρ_a1_ge hx0_pos.le
      linarith
    have hxj_le : ∀ j : Fin b, perronRightVal s ns j.succ ≤ (s : ℝ) * y / D := by
      intro j
      have heq_j := perron_joinCliqueUnion_eq_right (s := s) (ns := ns) hs1
        (i := j.succ) (by rw [hnsj_nat]; omega)
      rw [← hρ_def, ← hy_def] at heq_j
      have hnsj : (ns j.succ : ℝ) = (p : ℝ) := by exact_mod_cast hnsj_nat j
      rw [hnsj] at heq_j
      have hxj_pos : 0 < perronRightVal s ns j.succ :=
        perronRightVal_pos hs1 (by rw [hnsj_nat]; omega)
      rw [le_div_iff₀ hden_pos]
      have h1 : perronRightVal s ns j.succ * D ≤
          perronRightVal s ns j.succ * (ρ - ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hρ_p1_ge hxj_pos.le
      linarith
    rw [Fin.sum_univ_succ, ← hx0_def] at heq_l
    have hns0 : (ns 0 : ℝ) = (a : ℝ) := by exact_mod_cast hns0_nat
    have hnsj : ∀ j : Fin b, (ns j.succ : ℝ) = (p : ℝ) := fun j ↦ by
      exact_mod_cast hnsj_nat j
    simp_rw [hns0, hnsj] at heq_l
    have htail_sum : ∑ j : Fin b, (p : ℝ) * perronRightVal s ns j.succ ≤
        (b : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by
      calc ∑ j : Fin b, (p : ℝ) * perronRightVal s ns j.succ
          ≤ ∑ _ : Fin b, (p : ℝ) * ((s : ℝ) * y / D) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxj_le j) (Nat.cast_nonneg p)
        _ = (b : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    have hρ_ub : (ρ + 1) * y ≤
        ((s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) + (b : ℝ) * (p : ℝ) * (s : ℝ) / D) * y := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have h1 : (a : ℝ) * x0 ≤ (a : ℝ) * ((s : ℝ) * y / ((s : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hx0_le ha_nn
      calc (ρ + 1) * y
          = ((s : ℝ) - 1) * y + y + (a : ℝ) * x0 +
              ∑ j : Fin b, (p : ℝ) * perronRightVal s ns j.succ := by linarith
        _ ≤ ((s : ℝ) - 1) * y + y + (a : ℝ) * ((s : ℝ) * y / ((s : ℝ) + 1)) +
              (b : ℝ) * (p : ℝ) * ((s : ℝ) * y / D) := by linarith
        _ = ((s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
              (b : ℝ) * (p : ℝ) * (s : ℝ) / D) * y := by ring
    have hρ_ub' : ρ + 1 ≤
        (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) + (b : ℝ) * (p : ℝ) * (s : ℝ) / D :=
      le_of_mul_le_mul_right hρ_ub hy_pos
    have hquad_rhs :
        (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) + (b : ℝ) * (p : ℝ) * (s : ℝ) / D <
          ((n - b * p : ℕ) : ℝ) + 1 := by
      have hcast_prod :
          (b : ℝ) * (p : ℝ) * (s : ℝ) * ((s : ℝ) + 1) < ((n - b * p + 1 : ℕ) : ℝ) * D := by
        have hnat : b * p * s * (s + 1) < (n - b * p + 1) * (n - b * p - δ + s) := by
          rw [hbp]
          exact hquad_prod
        dsimp [D]
        exact_mod_cast hnat
      have has1_eq : (a : ℝ) + (s : ℝ) + 1 = ((n - b * p + 1 : ℕ) : ℝ) := by
        have hnat : a + s + 1 = n - b * p + 1 := by omega
        exact_mod_cast hnat
      have hnrhs_eq : ((n - b * p : ℕ) : ℝ) + 1 = ((n - b * p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (rfl : n - b * p + 1 = n - b * p + 1)
      have hs_split : (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) =
          ((n - b * p + 1 : ℕ) : ℝ) - ((n - b * p + 1 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
        fanLin_caseThree_rat_split (ne_of_gt hs1_pos) has1_eq
      have hterm_lt : (b : ℝ) * (p : ℝ) * (s : ℝ) / D <
          ((n - b * p + 1 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
        (div_lt_div_iff₀ hden_pos hs1_pos).mpr hcast_prod
      calc (s : ℝ) + (a : ℝ) * (s : ℝ) / ((s : ℝ) + 1) +
              (b : ℝ) * (p : ℝ) * (s : ℝ) / D
          < (((n - b * p + 1 : ℕ) : ℝ) - ((n - b * p + 1 : ℕ) : ℝ) / ((s : ℝ) + 1)) +
              ((n - b * p + 1 : ℕ) : ℝ) / ((s : ℝ) + 1) :=
            add_lt_add_of_le_of_lt (le_of_eq hs_split) hterm_lt
        _ = ((n - b * p : ℕ) : ℝ) + 1 := by rw [sub_add_cancel, hnrhs_eq]
    exact not_lt_of_ge hge (lt_of_add_lt_add_right (lt_of_le_of_lt hρ_ub' hquad_rhs))
  have hle_sub : ((n - b * p : ℕ) : ℝ) ≤ ((n + k - δ - 2 : ℕ) : ℝ) := by
    have hnat : n - b * p ≤ n + k - δ - 2 := by rw [hbp]; omega
    exact_mod_cast hnat
  have hfan_eq : (extremalFanLinGraph n δ k).adjSpectralRadius =
      (joinCliqueUnion δ
        (fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1)).adjSpectralRadius :=
    (adjSpectralRadius_joinCliqueUnion_fanLin_eq δ (n + k - 2 * δ - 1) (δ - k + 1) 1).symm
  have hfan_gt : ((n + k - δ - 2 : ℕ) : ℝ) < (extremalFanLinGraph n δ k).adjSpectralRadius := by
    rw [hfan_eq]
    let nsc : Fin (δ - k + 1 + 1) → ℕ := fanLinProfile (n + k - 2 * δ - 1) (δ - k + 1) 1
    have hnsc0 : 1 ≤ nsc 0 := by
      have h0 : nsc 0 = n + k - 2 * δ - 1 := fanLinProfile_zero _ _ _
      omega
    have hlt := lt_adjSpectralRadius_joinCliqueUnion_of_clique (s := δ) (ns := nsc)
      (by omega : 1 ≤ δ) (i := 0) hnsc0
      ⟨Fin.succ 0, Fin.succ_ne_zero 0, by
        have h1 : nsc (Fin.succ 0) = 1 := fanLinProfile_succ _ _ _ 0
        omega⟩
    have hcard : ((δ + nsc 0 : ℕ) : ℝ) - 1 = ((n + k - δ - 2 : ℕ) : ℝ) := by
      have hnat : δ + nsc 0 - 1 = n + k - δ - 2 := by
        have h0 : nsc 0 = n + k - 2 * δ - 1 := fanLinProfile_zero _ _ _
        omega
      rw [← hnat, Nat.cast_sub (by omega : 1 ≤ δ + nsc 0), Nat.cast_one]
    linarith
  rw [← hρ_def]
  linarith

end FanLinCaseThree

end Papers.arxiv_2605_27173
