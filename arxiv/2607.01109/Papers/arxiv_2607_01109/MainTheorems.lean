module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Aliabadi, Elliot Krop, "A $2/3$
   Bound for Vizing's Conjecture", arXiv:2607.01109, https://arxiv.org/abs/2607.01109. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01109.Partition

import Mathlib.Tactic.Linarith

/-!
# Main Theorems: The $2/3$ Bound for Vizing's Conjecture

Formalizes Sections 1, 4, and 5 of Mohsen
Aliabadi and Elliot Krop, *A $2/3$ Bound for Vizing's Conjecture* (`arXiv:2607.01109`):
Theorem 1.1, Corollary 1.2,
Theorem 1.3, Theorem 1.4, the
specializations recovering Brešar's and Steiner's bounds (Remark 4.1),
the classical packing bound (Remark 5.1), and a nontrivial
intended-domain witness on $C_4 \mathbin{\square} C_4$.

## Main declarations

- `Papers.arxiv_2607_01109.main_packing_bound`
- `Papers.arxiv_2607_01109.asymmetric_bound`
- `Papers.arxiv_2607_01109.symmetric_bound`
- `Papers.arxiv_2607_01109.two_thirds_vizing_bound`
- `Papers.arxiv_2607_01109.packing_function_bound`
- `Papers.arxiv_2607_01109.packing_function_global_bound`
- `Papers.arxiv_2607_01109.bresar_bound`
- `Papers.arxiv_2607_01109.steiner_packing_bound`
- `Papers.arxiv_2607_01109.classical_packing_bound`
- `Papers.arxiv_2607_01109.nonvacuity_witness_cycleGraph_four`

## Source correspondence

Corresponds to `Aliabadi_Krop_two-thirds_bound_for_Vizing_s_conjecture.tex`
(`arXiv:2607.01109`, Sections 1, 4, and 5):
- `\label{thm:main-packing}` / `\label{eq:main-packing}` (L161–174, L586–619):
  `main_packing_bound`
- `\label{cor:asymmetric}` / `\label{eq:asymmetric}` / `\label{eq:symmetric}`
  (L180–196, L679–694): `asymmetric_bound`, `symmetric_bound`
- `\label{thm:two-thirds}` (L198–203, L696–699): `two_thirds_vizing_bound`
- `\label{thm:packing-function}` / `\label{eq:packing-function}` /
  `\label{eq:packing-function-global}` (L212–228, L621–660): `packing_function_bound`,
  `packing_function_global_bound`
- `\label{rem:choice-P}` (L662–675): `bresar_bound`, `steiner_packing_bound`
- `\label{rem:comparison}` (L701–723): `classical_packing_bound`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_01109

open SimpleGraph

section MainResults

variable {V W : Type*}

/-- **Theorem 1.1**: for all finite graphs $G$ and $H$ and every
$2$-packing $P \subseteq V(H)$, putting $r := |P|$, $W := V(H) \setminus N_H[P]$, and
$s := \gamma_H(W)$,
\[
  \gamma(G \mathbin{\square} H)
  \ge \frac{r\,\gamma(G)}{3} + \frac{(r + s)(2\gamma(G) - \rho(G))}{3}.
\] -/
theorem main_packing_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Finset W) (hP : H.IsTwoPacking (P : Set W)) :
    ((G □ H).dominationNumber : ℝ) ≥
      (P.card : ℝ) * (G.dominationNumber : ℝ) / 3 +
        ((P.card : ℝ) + (H.subsetDominationNumber (leftoverRegion H P) : ℝ)) *
          (2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ)) / 3 := by
  obtain ⟨D, hD, hDcard⟩ := (G □ H).exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨Q, hQ, hQcard⟩ :=
    H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (leftoverRegion H P)
  obtain ⟨π, hπ⟩ := exists_isLeftoverPartition H P Q hQ
  have hlayer : (D.card : ℝ) = (packingLayerCard D P : ℝ) +
      (packingNeighborLayerCard H D P : ℝ) + (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast card_eq_layer_sum H D P
  have hsumL : ∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ) ≤
      (packingNeighborLayerCard H D P : ℝ) + (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast sum_card_verticallyDominatedSet_le hQcard hπ
  have hpb : (P.card : ℝ) * (G.dominationNumber : ℝ) ≤
      (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) := by
    exact_mod_cast packing_blocks_bound hD hP
  have hsec := second_count_packing hD hP
  have hleft := leftover_parts_packing hD hπ
  rw [← hDcard, ← hQcard]
  linarith

/-- Helper: if `P` is a `2`-packing of `H` and `W = V(H) \ N_H[P]`, then
$\gamma(H) \le |P| + \gamma_H(W)$. -/
private lemma dominationNumber_le_card_add_leftover [Fintype W] (H : SimpleGraph W)
    (P : Finset W) :
    H.dominationNumber ≤ P.card + H.subsetDominationNumber (leftoverRegion H P) := by
  classical
  obtain ⟨Q, hQ, hQcard⟩ :=
    H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (leftoverRegion H P)
  have hPQ : H.IsDominatingSet ((P ∪ Q : Finset W) : Set W) := by
    rw [← H.isSubsetDominatingSet_univ_iff, SimpleGraph.isSubsetDominatingSet_iff]
    intro u _
    by_cases hu : u ∈ H.setClosedNeighborSet (P : Set W)
    · rcases (H.mem_setClosedNeighborSet _ u).mp hu with huP | ⟨p, hpP, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left Q (Finset.mem_coe.mp huP)))
      · exact Or.inr
          ⟨p, Finset.mem_coe.mpr (Finset.mem_union_left Q (Finset.mem_coe.mp hpP)), hadj⟩
    · have huW : u ∈ leftoverRegion H P := (mem_leftoverRegion H P u).mpr hu
      rcases (H.isSubsetDominatingSet_iff _ _).mp hQ u huW with huQ | ⟨q, hqQ, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right P (Finset.mem_coe.mp huQ)))
      · exact Or.inr
          ⟨q, Finset.mem_coe.mpr (Finset.mem_union_right P (Finset.mem_coe.mp hqQ)), hadj⟩
  calc
    H.dominationNumber ≤ (P ∪ Q).card := H.dominationNumber_le_of_isDominatingSet hPQ
    _ ≤ P.card + Q.card := Finset.card_union_le P Q
    _ = P.card + H.subsetDominationNumber (leftoverRegion H P) := by rw [hQcard]

/-- **Corollary 1.2, asymmetric bound**: for all finite graphs $G$ and
$H$,
\[
  \gamma(G \mathbin{\square} H)
  \ge \frac{2\gamma(G)\gamma(H) + \rho(H)\gamma(G) - \rho(G)\gamma(H)}{3}.
\] -/
theorem asymmetric_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (2 * (G.dominationNumber : ℝ) * (H.dominationNumber : ℝ) +
        (H.packingNumber : ℝ) * (G.dominationNumber : ℝ) -
        (G.packingNumber : ℝ) * (H.dominationNumber : ℝ)) / 3 := by
  obtain ⟨P, hP, hPcard⟩ := H.exists_isTwoPacking_card_eq_packingNumber
  have hmain := main_packing_bound G H P hP
  have hrs : (H.dominationNumber : ℝ) ≤
      (P.card : ℝ) + (H.subsetDominationNumber (leftoverRegion H P) : ℝ) := by
    exact_mod_cast dominationNumber_le_card_add_leftover H P
  have hrho : (G.packingNumber : ℝ) ≤ (G.dominationNumber : ℝ) := by
    exact_mod_cast G.packingNumber_le_dominationNumber
  have hpos : (0 : ℝ) ≤ 2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ) := by
    have : (0 : ℝ) ≤ (G.dominationNumber : ℝ) := Nat.cast_nonneg _
    linarith
  have hmul : (H.dominationNumber : ℝ) * (2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ)) ≤
      ((P.card : ℝ) + (H.subsetDominationNumber (leftoverRegion H P) : ℝ)) *
        (2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ)) :=
    mul_le_mul_of_nonneg_right hrs hpos
  rw [hPcard] at hmain hmul
  linarith

/-- **Corollary 1.2, symmetric bound**: for all finite graphs $G$ and
$H$,
\[
  \gamma(G \mathbin{\square} H)
  \ge \frac{2\gamma(G)\gamma(H) + |\rho(H)\gamma(G) - \rho(G)\gamma(H)|}{3}.
\] -/
theorem symmetric_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (2 * (G.dominationNumber : ℝ) * (H.dominationNumber : ℝ) +
        |(H.packingNumber : ℝ) * (G.dominationNumber : ℝ) -
          (G.packingNumber : ℝ) * (H.dominationNumber : ℝ)|) / 3 := by
  have h1 := asymmetric_bound G H
  have h2 := asymmetric_bound H G
  rw [dominationNumber_boxProd_comm H G] at h2
  rcases le_or_gt 0 ((H.packingNumber : ℝ) * (G.dominationNumber : ℝ) -
      (G.packingNumber : ℝ) * (H.dominationNumber : ℝ)) with hge | hlt
  · rw [abs_of_nonneg hge]; linarith
  · rw [abs_of_neg hlt]; linarith

/-- **Theorem 1.3**: for all finite graphs $G$ and $H$,
\[
  \gamma(G \mathbin{\square} H) \ge \frac{2}{3}\gamma(G)\gamma(H).
\] -/
theorem two_thirds_vizing_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (2 / 3 : ℝ) * (G.dominationNumber : ℝ) * (H.dominationNumber : ℝ) := by
  have hsym := symmetric_bound G H
  have habs : (0 : ℝ) ≤ |(H.packingNumber : ℝ) * (G.dominationNumber : ℝ) -
      (G.packingNumber : ℝ) * (H.dominationNumber : ℝ)| := abs_nonneg _
  linarith

/-- **Theorem 1.4, part 1**: in the setting of Theorem 1.1,
\[
  \gamma(G \mathbin{\square} H)
  \ge r\,\gamma(G) - \frac{r\,\rho^{\{2\}}(G)}{8}
    + \frac{s\,(3\gamma(G) - \rho^{\{2\}}(G))}{4}.
\] -/
theorem packing_function_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (P : Finset W) (hP : H.IsTwoPacking (P : Set W)) :
    ((G □ H).dominationNumber : ℝ) ≥
      (P.card : ℝ) * (G.dominationNumber : ℝ) -
        (P.card : ℝ) * (G.kPackingNumber 2 : ℝ) / 8 +
        (H.subsetDominationNumber (leftoverRegion H P) : ℝ) *
          (3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ)) / 4 := by
  obtain ⟨D, hD, hDcard⟩ := (G □ H).exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨Q, hQ, hQcard⟩ :=
    H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (leftoverRegion H P)
  obtain ⟨π, hπ⟩ := exists_isLeftoverPartition H P Q hQ
  have hlayer : (D.card : ℝ) = (packingLayerCard D P : ℝ) +
      (packingNeighborLayerCard H D P : ℝ) + (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast card_eq_layer_sum H D P
  have hsumL : ∑ q ∈ Q, ((verticallyDominatedSet H D (π q : Set W)).card : ℝ) ≤
      (packingNeighborLayerCard H D P : ℝ) + (leftoverLayerCard H D P : ℝ) := by
    exact_mod_cast sum_card_verticallyDominatedSet_le hQcard hπ
  have hpb : (P.card : ℝ) * (G.dominationNumber : ℝ) ≤
      (packingLayerCard D P : ℝ) + (packingNeighborLayerCard H D P : ℝ) := by
    exact_mod_cast packing_blocks_bound hD hP
  have hsec := second_count_packing_function hD hP
  have hleft := leftover_parts_packing_function hD hπ
  rw [← hDcard, ← hQcard]
  linarith

/-- **Theorem 1.4, part 2**: for all finite graphs $G$ and
$H$,
\[
  \gamma(G \mathbin{\square} H)
  \ge \frac{2(3\gamma(G) - \rho^{\{2\}}(G))\gamma(H) + \rho(H)(2\gamma(G) + \rho^{\{2\}}(G))}{8}.
\] -/
theorem packing_function_global_bound [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (2 * (3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ)) * (H.dominationNumber : ℝ) +
        (H.packingNumber : ℝ) * (2 * (G.dominationNumber : ℝ) + (G.kPackingNumber 2 : ℝ))) / 8 := by
  obtain ⟨P, hP, hPcard⟩ := H.exists_isTwoPacking_card_eq_packingNumber
  have hpf := packing_function_bound G H P hP
  have hrs : (H.dominationNumber : ℝ) ≤
      (P.card : ℝ) + (H.subsetDominationNumber (leftoverRegion H P) : ℝ) := by
    exact_mod_cast dominationNumber_le_card_add_leftover H P
  have hrho2 : (G.kPackingNumber 2 : ℝ) ≤ 2 * (G.dominationNumber : ℝ) := by
    exact_mod_cast G.kPackingNumber_le_mul_dominationNumber 2
  have hpos : (0 : ℝ) ≤ 3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ) := by
    have : (0 : ℝ) ≤ (G.dominationNumber : ℝ) := Nat.cast_nonneg _
    linarith
  have hmul : ((H.dominationNumber : ℝ) - (P.card : ℝ)) *
        (3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ)) ≤
      (H.subsetDominationNumber (leftoverRegion H P) : ℝ) *
        (3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos
  rw [hPcard] at hpf hmul
  linarith

/-- Specialization of Theorem 1.1 to $P = \varnothing$ (Remark 4.1),
recovering Brešar's bound:
$\gamma(G \mathbin{\square} H) \ge \frac{2\gamma(G) - \rho(G)}{3}\gamma(H)$. -/
theorem bresar_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (2 * (G.dominationNumber : ℝ) - (G.packingNumber : ℝ)) / 3 * (H.dominationNumber : ℝ) := by
  have hmain := main_packing_bound G H ∅ (by simp)
  have hreg : leftoverRegion H ∅ = Set.univ := by
    ext u; simp [leftoverRegion_def, H.setClosedNeighborSet_empty]
  rw [Finset.card_empty, Nat.cast_zero, hreg, H.subsetDominationNumber_univ] at hmain
  linarith

/-- Specialization of Theorem 1.4 to $P = \varnothing$ (Remark 4.1),
recovering Steiner's `2`-packing function bound:
$\gamma(G \mathbin{\square} H) \ge \frac{3\gamma(G) - \rho^{\{2\}}(G)}{4}\gamma(H)$. -/
theorem steiner_packing_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    ((G □ H).dominationNumber : ℝ) ≥
      (3 * (G.dominationNumber : ℝ) - (G.kPackingNumber 2 : ℝ)) / 4 *
        (H.dominationNumber : ℝ) := by
  have hpf := packing_function_bound G H ∅ (by simp)
  have hreg : leftoverRegion H ∅ = Set.univ := by
    ext u; simp [leftoverRegion_def, H.setClosedNeighborSet_empty]
  rw [Finset.card_empty, Nat.cast_zero, hreg, H.subsetDominationNumber_univ] at hpf
  linarith

private lemma classical_packing_bound_right {A B : Type*} [Fintype A] [Fintype B]
    (G₁ : SimpleGraph A) (G₂ : SimpleGraph B) :
    G₂.packingNumber * G₁.dominationNumber ≤ (G₁ □ G₂).dominationNumber := by
  obtain ⟨D, hD, hDcard⟩ := (G₁ □ G₂).exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨P, hP, hPcard⟩ := G₂.exists_isTwoPacking_card_eq_packingNumber
  have hpb := packing_blocks_bound hD hP
  have hlayer := card_eq_layer_sum G₂ D P
  rw [← hPcard, ← hDcard]
  omega

/-- Classical packing bound (Remark 5.1):
$\gamma(G \mathbin{\square} H) \ge \max\{\rho(G)\gamma(H), \rho(H)\gamma(G)\}$. -/
theorem classical_packing_bound [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    max (G.packingNumber * H.dominationNumber) (H.packingNumber * G.dominationNumber) ≤
      (G □ H).dominationNumber := by
  refine max_le ?_ (classical_packing_bound_right G H)
  rw [dominationNumber_boxProd_comm G H]
  exact classical_packing_bound_right H G

/-- Intended-domain joint non-vacuity witness on $C_4 \mathbin{\square} C_4$: both factors are
nontrivial non-complete non-edgeless graphs with $\gamma(C_4) = 2$, $\rho(C_4) = 1$,
$\rho^{\{2\}}(C_4) = 2$, and Theorem 1.3 gives
$\gamma(C_4 \mathbin{\square} C_4) \ge \frac{8}{3}$. -/
theorem nonvacuity_witness_cycleGraph_four :
    (cycleGraph 4).dominationNumber = 2 ∧
      (cycleGraph 4).packingNumber = 1 ∧
      (cycleGraph 4).kPackingNumber 2 = 2 ∧
      (((cycleGraph 4) □ (cycleGraph 4)).dominationNumber : ℝ) ≥ (8 / 3 : ℝ) := by
  refine ⟨SimpleGraph.dominationNumber_cycleGraph_four,
    SimpleGraph.packingNumber_cycleGraph_four,
    SimpleGraph.kPackingNumber_cycleGraph_four_two, ?_⟩
  have h := two_thirds_vizing_bound (cycleGraph 4) (cycleGraph 4)
  rw [SimpleGraph.dominationNumber_cycleGraph_four] at h
  norm_num at h ⊢
  linarith

end MainResults

end Papers.arxiv_2607_01109
