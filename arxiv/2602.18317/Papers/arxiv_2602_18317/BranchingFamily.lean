module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.BranchingSetup

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching Family Proof: Claim 1 (`clm:set_X`) of `arXiv:2602.18317`

Proves Claim 1 (`clm:set_X`, `main.tex:451-472`) for the step-counted branching family
`buildBranchingFamily` defined in `BranchingSetup.lean`: soundness of Properties 1–2,
existence of a low-weight pair `(X, J)` for every optimal independent set `I'` (Property 3),
and explicit family-size and step-counted running-time bounds (Property 4).

## Main results

* `Papers.arxiv_2602_18317.claim_set_X`: Claim 1 (`clm:set_X`) of Section 3.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section BranchingFamily

variable {V : Type*}

/-! ### 1. Soundness (Properties 1 & 2) and Time/Length Bounds of `branchForI0` -/

/-- Claim 8 case (`D ⊆ V₂`) of `branchForHeight_pair_sound`, parameterized by opaque
`V₂, H₂, D_fib, a₁, L` so elaboration never unfolds `timedCones`/`timedFindMinHeavyArc`. -/
private lemma branchForHeight_pair_sound_in_V2 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t K_strata : ℕ} (ht : 4 ≤ t) (hK : 1 ≤ K_strata)
    (V₁ : Finset V) (H₁ : List ↥(V₁ : Set V)) (hm₁ : 0 < H₁.length)
    (hH₁_short : IsShortestLongHole (G.induce (V₁ : Set V)) t H₁)
    (hH₁_gt : max (2 * t + 8) (6 * (2 * (4 * K_strata + 1) * K_strata)) < H₁.length)
    (h'' : ℕ) (hh'1 : 1 ≤ h'') (hh'K : h'' ≤ K_strata)
    (V₂ : Finset ↥(V₁ : Set V)) (H₂ : List ↥(V₂ : Set ↥(V₁ : Set V)))
    (hH₂_len : H₂.length = H₁.length)
    (hH₂_val : ∀ i : Fin H₂.length, H₂[i].1 = H₁[i.val]'(hH₂_len ▸ i.isLt))
    (hH₂_short : IsShortestLongHole ((G.induce (V₁ : Set V)).induce (V₂ : Set ↥(V₁ : Set V))) t H₂)
    (hattach₂ : ∀ v : ↥(V₂ : Set ↥(V₁ : Set V)), v ∉ H₂ →
      ∃ c < H₂.length, ∀ i : Fin H₂.length,
        ((G.induce (V₁ : Set V)).induce (V₂ : Set ↥(V₁ : Set V))).Adj v H₂[i] →
          cyclicFwd H₂.length c i.val < 3)
    (hlayers₂ : ∀ v : ↥(V₂ : Set ↥(V₁ : Set V)), ∃ r ≤ h'' - 1,
      v ∈ bfsLayer ((G.induce (V₁ : Set V)).induce (V₂ : Set ↥(V₁ : Set V))) {u | u ∈ H₂} r)
    (D_fib : Fin H₁.length → Finset ↥(V₁ : Set V))
    (hD_fib_sub : ∀ i x, x ∈ D_fib i → x ∈ V₂)
    (hfib_iff : ∀ (v : ↥(V₂ : Set ↥(V₁ : Set V))) (idx : Fin H₂.length),
      v ∈ coneFiber ((G.induce (V₁ : Set V)).induce (V₂ : Set ↥(V₁ : Set V))) {z | z ∈ H₂} H₂[idx] ↔
        v.1 ∈ D_fib ⟨idx.val, hH₂_len ▸ idx.isLt⟩)
    (a₁ L : ℕ) (ha₁_lt : a₁ < H₁.length) (hL1 : 1 ≤ L) (hLle : L ≤ (H₁.length + 5) / 6)
    (hheavy : V₂.card ≤ 6 * (arcFiberUnion hm₁ D_fib a₁ L).card)
    (hmin_arc : ∀ L' < L, 1 ≤ L' → ∀ a' < H₁.length,
      6 * (arcFiberUnion hm₁ D_fib a' L').card < V₂.card)
    (j₃ j₄ : ℕ) (hj₃ : j₃ < K_strata) (hj₄ : j₄ < K_strata)
    (p1 D : Finset V) (hDne : D.Nonempty) (hDsub : ∀ v ∈ D, v ∉ p1)
    (hDconn : (G.induce (D : Set V)).Connected) :
    let b := 4 * K_strata + 1
    let d := 2 * b * K_strata
    let m := H₁.length
    let a := (a₁ + m - d + 2 * j₃ * b) % m
    let a' := (a₁ + L + 2 * j₄ * b) % m
    D ⊆ V₂.image Subtype.val →
    (arcFiberUnion hm₁ D_fib a b).image Subtype.val ⊆ p1 →
    (arcFiberUnion hm₁ D_fib a' b).image Subtype.val ⊆ p1 →
    (L ≤ d → closedNbhdFinset G
      ((Finset.Ico b (cyclicFwd m a a')).image
        fun r ↦ (H₁[(a + r) % m]'(Nat.mod_lt _ hm₁)).1) ⊆ p1) →
    (∃ H : List V, IsHoleList G t H ∧ ∀ u ∈ H, ∀ v ∈ D, v ≠ u ∧ ¬ G.Adj u v) ∨
      6 * D.card ≤ 5 * Fintype.card V := by
  intro b d m a a' hD_V₂ hX₃_sub hX₄_sub hX₅_sub
  let G₁ := G.induce (V₁ : Set V)
  let G₂ := G₁.induce (V₂ : Set ↥(V₁ : Set V))
  have hcardV₁ : Fintype.card ↥(V₁ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
  have hH₂_pos : 0 < H₂.length := hH₂_len ▸ hm₁
  have hm_gt : max (2 * t + 8) (6 * d) < m := hH₁_gt
  have h2j3 : 2 * j₃ * b + 2 * b ≤ d := by
    have h1' : j₃ + 1 ≤ K_strata := by omega
    calc 2 * j₃ * b + 2 * b = 2 * b * (j₃ + 1) := by ring
      _ ≤ 2 * b * K_strata := Nat.mul_le_mul_left _ h1'
  have h2j4 : 2 * j₄ * b + 2 * b ≤ d := by
    have h1' : j₄ + 1 ≤ K_strata := by omega
    calc 2 * j₄ * b + 2 * b = 2 * b * (j₄ + 1) := by ring
      _ ≤ 2 * b * K_strata := Nat.mul_le_mul_left _ h1'
  have hfwd_val : cyclicFwd m a a' = d - 2 * j₃ * b + L + 2 * j₄ * b := by
    have hlt : d - 2 * j₃ * b + L + 2 * j₄ * b < m := by omega
    have hadd_mod : (a + (d - 2 * j₃ * b + L + 2 * j₄ * b)) % m = a' % m := by
      calc (a + (d - 2 * j₃ * b + L + 2 * j₄ * b)) % m
          = (a₁ + m - d + 2 * j₃ * b + (d - 2 * j₃ * b + L + 2 * j₄ * b)) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (m + (a₁ + L + 2 * j₄ * b)) % m := by congr 1; omega
        _ = (a₁ + L + 2 * j₄ * b) % m := Nat.add_mod_left _ _
        _ = a' % m := by rw [Nat.mod_mod]
    have h1 := cyclicFwd_add_right hm₁ a (r := d - 2 * j₃ * b + L + 2 * j₄ * b) hlt
    rw [← cyclicFwd_mod, hadd_mod, cyclicFwd_mod] at h1
    exact h1
  have hfwd_val' : cyclicFwd H₁.length a a' = d - 2 * j₃ * b + L + 2 * j₄ * b := hfwd_val
  have hsep_aa' : 2 * b ≤ cyclicDist m a a' := by
    have hne : a % m ≠ a' % m := by
      intro hmod
      have h0 : cyclicFwd m a a' = 0 := (cyclicFwd_eq_zero_iff hm₁ a a').mpr hmod
      omega
    rw [cyclicDist_eq_min_sub hm₁ hne]; omega
  have hclm8 := claim_two_strata_disconnecting (G := G₂) ht hH₂_short (by omega)
    hattach₂ (h' := h'' - 1) (b := b) (by omega) hlayers₂ (a := a) (a' := a')
    (by simpa [hH₂_len] using hsep_aa')
  obtain ⟨hdisj8, hcov8, hnadj8, _, _, _⟩ := hclm8
  have hD_V₂_mem : ∀ v ∈ D, ∃ hv₁ : v ∈ V₁, (⟨v, hv₁⟩ : ↥(V₁ : Set V)) ∈ V₂ := by
    intro v hv; rcases Finset.mem_image.mp (hD_V₂ hv) with ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
  let side1 : Set ↥(V₂ : Set ↥(V₁ : Set V)) :=
    {v | v ∉ (strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a b ∪
        strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a' b) ∧
      ∃ r, b ≤ r ∧ r < cyclicFwd H₂.length a a' ∧
        v ∈ coneFiber G₂ {z | z ∈ H₂} (H₂[(a + r) % H₂.length]'(Nat.mod_lt _ hH₂_pos))}
  let side2 : Set ↥(V₂ : Set ↥(V₁ : Set V)) :=
    {v | v ∉ (strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a b ∪
        strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a' b) ∧
      ∃ r, cyclicFwd H₂.length a a' + b ≤ r ∧ r < H₂.length ∧
        v ∈ coneFiber G₂ {z | z ∈ H₂} (H₂[(a + r) % H₂.length]'(Nat.mod_lt _ hH₂_pos))}
  have hrange : Set.range (fun i : Fin H₂.length ↦ H₂[i]) = {z | z ∈ H₂} := by
    ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem _, fun hz ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz; exact ⟨⟨i, hi⟩, rfl⟩⟩
  have hD_nsep : ∀ v ∈ D, ∀ (hv₁ : v ∈ V₁) (hv₂ : (⟨v, hv₁⟩ : ↥(V₁ : Set V)) ∈ V₂),
      (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∉
        (strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a b ∪
          strataUnion G₂ hH₂_pos (fun i : Fin H₂.length ↦ H₂[i]) a' b) := by
    intro v hv hv₁ hv₂ hmem
    have hvnp := hDsub v hv
    rcases hmem with h1 | h2
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hH₂_pos).mp h1
      rw [hrange] at hmk
      have hDf := (hfib_iff ⟨⟨v, hv₁⟩, hv₂⟩ ⟨(a + k) % H₂.length, Nat.mod_lt _ hH₂_pos⟩).mp
        (mem_coneFiber_iff.mpr hmk)
      have hmem3 : ⟨v, hv₁⟩ ∈ arcFiberUnion hm₁ D_fib a b := by
        rw [mem_arcFiberUnion_iff]
        exact ⟨k, hk, by simpa [hH₂_len] using hDf⟩
      exact hvnp (hX₃_sub (Finset.mem_image.mpr ⟨⟨v, hv₁⟩, hmem3, rfl⟩))
    · obtain ⟨k, hk, hmk⟩ := (mem_strataUnion_iff hH₂_pos).mp h2
      rw [hrange] at hmk
      have hDf := (hfib_iff ⟨⟨v, hv₁⟩, hv₂⟩ ⟨(a' + k) % H₂.length, Nat.mod_lt _ hH₂_pos⟩).mp
        (mem_coneFiber_iff.mpr hmk)
      have hmem4 : ⟨v, hv₁⟩ ∈ arcFiberUnion hm₁ D_fib a' b := by
        rw [mem_arcFiberUnion_iff]
        exact ⟨k, hk, by simpa [hH₂_len] using hDf⟩
      exact hvnp (hX₄_sub (Finset.mem_image.mpr ⟨⟨v, hv₁⟩, hmem4, rfl⟩))
  obtain ⟨d₀, hd₀⟩ := hDne
  obtain ⟨hd₀₁, hd₀₂⟩ := hD_V₂_mem d₀ hd₀
  have hD_side :
      (∀ v ∈ D, ∀ (hv₁ : v ∈ V₁) (hv₂ : (⟨v, hv₁⟩ : ↥(V₁ : Set V)) ∈ V₂),
        (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side1) ∨
      (∀ v ∈ D, ∀ (hv₁ : v ∈ V₁) (hv₂ : (⟨v, hv₁⟩ : ↥(V₁ : Set V)) ∈ V₂),
        (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side2) := by
    rcases hcov8 ⟨⟨d₀, hd₀₁⟩, hd₀₂⟩ (hD_nsep d₀ hd₀ hd₀₁ hd₀₂) with h0s1 | h0s2
    · left
      intro v hv hv₁ hv₂
      obtain ⟨q⟩ := hDconn ⟨d₀, hd₀⟩ ⟨v, hv⟩
      have hwalk : ∀ {x y : ↥(D : Set V)} (w : (G.induce (D : Set V)).Walk x y)
          (hx₁ : x.1 ∈ V₁) (hx₂ : (⟨x.1, hx₁⟩ : ↥(V₁ : Set V)) ∈ V₂)
          (hy₁ : y.1 ∈ V₁) (hy₂ : (⟨y.1, hy₁⟩ : ↥(V₁ : Set V)) ∈ V₂),
          (⟨⟨x.1, hx₁⟩, hx₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side1 →
          (⟨⟨y.1, hy₁⟩, hy₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side1 := by
        intro x y w
        induction w with
        | nil => intro _ _ _ _ hx; exact hx
        | @cons x₁ x₂ _ hadj _ ih =>
          intro hx1₁ hx1₂ hx3₁ hx3₂ hx1s
          obtain ⟨hx2₁, hx2₂⟩ := hD_V₂_mem x₂.1 x₂.2
          rcases hcov8 ⟨⟨x₂.1, hx2₁⟩, hx2₂⟩ (hD_nsep x₂.1 x₂.2 hx2₁ hx2₂) with h2s1 | h2s2
          · exact ih hx2₁ hx2₂ hx3₁ hx3₂ h2s1
          · exact (hnadj8 _ hx1s _ h2s2 hadj).elim
      exact hwalk q hd₀₁ hd₀₂ hv₁ hv₂ h0s1
    · right
      intro v hv hv₁ hv₂
      obtain ⟨q⟩ := hDconn ⟨d₀, hd₀⟩ ⟨v, hv⟩
      have hwalk : ∀ {x y : ↥(D : Set V)} (w : (G.induce (D : Set V)).Walk x y)
          (hx₁ : x.1 ∈ V₁) (hx₂ : (⟨x.1, hx₁⟩ : ↥(V₁ : Set V)) ∈ V₂)
          (hy₁ : y.1 ∈ V₁) (hy₂ : (⟨y.1, hy₁⟩ : ↥(V₁ : Set V)) ∈ V₂),
          (⟨⟨x.1, hx₁⟩, hx₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side2 →
          (⟨⟨y.1, hy₁⟩, hy₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ side2 := by
        intro x y w
        induction w with
        | nil => intro _ _ _ _ hx; exact hx
        | @cons x₁ x₂ _ hadj _ ih =>
          intro hx1₁ hx1₂ hx3₁ hx3₂ hx1s
          obtain ⟨hx2₁, hx2₂⟩ := hD_V₂_mem x₂.1 x₂.2
          rcases hcov8 ⟨⟨x₂.1, hx2₁⟩, hx2₂⟩ (hD_nsep x₂.1 x₂.2 hx2₁ hx2₂) with h2s1 | h2s2
          · exact (hnadj8 _ h2s1 _ hx1s hadj.symm).elim
          · exact ih hx2₁ hx2₂ hx3₁ hx3₂ h2s2
      exact hwalk q hd₀₁ hd₀₂ hv₁ hv₂ h0s2
  rcases hD_side with hD_s1 | hD_s2
  · by_cases hLd : L ≤ d
    · left
      refine ⟨H₁.map Subtype.val,
        isHoleList_map_val_iff.mpr (isShortestLongHole_iff.mp hH₁_short).1,
        fun u hu v hv ↦ ?_⟩
      obtain ⟨hv₁, hv₂⟩ := hD_V₂_mem v hv
      have hvs1 := hD_s1 v hv hv₁ hv₂
      have hvnp : v ∉ closedNbhdFinset G ((Finset.Ico b (cyclicFwd m a a')).image
          fun r' ↦ (H₁[(a + r') % m]'(Nat.mod_lt _ hm₁)).1) :=
        fun hmem ↦ hDsub v hv (hX₅_sub hLd hmem)
      rw [mem_closedNbhdFinset_iff, not_or] at hvnp
      obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hu
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu₁
      set r := cyclicFwd m a idx
      have hr_lt : r < m := cyclicFwd_lt hm₁ a idx
      have hmod_r : (a + r) % m = idx := by
        rw [add_cyclicFwd_mod hm₁, Nat.mod_eq_of_lt hidx]
      let u₂ : ↥(V₂ : Set ↥(V₁ : Set V)) := H₂[(a + r) % H₂.length]'(Nat.mod_lt _ hH₂_pos)
      have hu₂_val : u₂.1 = H₁[idx]'hidx := by
        have h1 := hH₂_val ⟨(a + r) % H₂.length, Nat.mod_lt _ hH₂_pos⟩
        simpa [u₂, m, hH₂_len, hmod_r] using h1
      have hcontra : ¬ (v = (H₁[idx]'hidx).1 ∨ G.Adj (H₁[idx]'hidx).1 v) := by
        intro hEA
        have hcf : (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈
            coneFiber G₂ {z | z ∈ H₂} u₂ := by
          rw [mem_coneFiber_iff]
          have huH₂ : u₂ ∈ {z | z ∈ H₂} := List.getElem_mem _
          rcases hEA with rfl | hadj
          · have heq_u : (⟨⟨(H₁[idx]'hidx).1, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) = u₂ :=
              Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hu₂_val.symm))
            rw [heq_u]
            refine mem_cone_iff.mpr ⟨huH₂, 0, Walk.nil, isVerticalWalk_iff.mpr
              ⟨le_rfl, rfl, fun k hk ↦ ?_⟩⟩
            have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa [Walk.length_nil] using hk)
            subst hk0; simpa [bfsLayer_zero] using huH₂
          · by_cases hvH₂ : (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈ {z | z ∈ H₂}
            · exfalso
              obtain ⟨r0, hr0l, hr0u, hvr0⟩ := hvs1.2
              have hcone_v := cone_eq_singleton_of_mem (G := G₂) (A := {z | z ∈ H₂}) hvH₂
              have hmem0 := mem_coneFiber_iff.mp hvr0
              rw [hcone_v, Set.mem_singleton_iff] at hmem0
              have hval0 := hH₂_val ⟨(a + r0) % H₂.length, Nat.mod_lt _ hH₂_pos⟩
              have hveq : v = (H₁[(a + r0) % m]'(Nat.mod_lt _ hm₁)).1 := by
                have h1 := congrArg (fun x : ↥(V₂ : Set ↥(V₁ : Set V)) ↦ x.1.1) hmem0.symm
                have h2 := congrArg Subtype.val hval0
                simpa [hH₂_len] using h1.trans h2
              exact hvnp.1 (Finset.mem_image.mpr ⟨r0,
                Finset.mem_Ico.mpr ⟨hr0l, by simpa [hH₂_len] using hr0u⟩, hveq.symm⟩)
            · have hadj₂ : G₂.Adj u₂ ⟨⟨v, hv₁⟩, hv₂⟩ := by
                change G.Adj u₂.1.1 v
                rwa [hu₂_val]
              refine mem_cone_iff.mpr ⟨huH₂, 1, Walk.cons hadj₂ Walk.nil,
                isVerticalWalk_iff.mpr ⟨Nat.zero_le 1, rfl, fun k hk ↦ ?_⟩⟩
              have hlen1 : (Walk.cons hadj₂ Walk.nil : G₂.Walk _ _).length = 1 := rfl
              rw [hlen1] at hk
              cases k with
              | zero => simpa [bfsLayer_zero] using huH₂
              | succ k' =>
                have hk0 : k' = 0 := by omega
                subst hk0
                obtain ⟨j, _, hvj⟩ := hlayers₂ ⟨⟨v, hv₁⟩, hv₂⟩
                have hu0 : u₂ ∈ bfsLayer G₂ {z | z ∈ H₂} 0 := by rwa [bfsLayer_zero]
                have hjle : j ≤ 1 := bfsLayer_adj_le_succ hu0 hvj hadj₂
                have hjne0 : j ≠ 0 := fun h0 ↦ hvH₂ (by
                  have h0' : ⟨⟨v, hv₁⟩, hv₂⟩ ∈ bfsLayer G₂ {z | z ∈ H₂} 0 := h0 ▸ hvj
                  rwa [bfsLayer_zero] at h0')
                have hj1 : j = 1 := by omega
                change (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈
                  bfsLayer G₂ {z | z ∈ H₂} 1
                exact hj1 ▸ hvj
        by_cases hr1 : r < b
        · apply hvs1.1; left
          rw [mem_strataUnion_iff]
          exact ⟨r, hr1, by rw [hrange]; exact mem_coneFiber_iff.mp hcf⟩
        · by_cases hr2 : r < cyclicFwd m a a'
          · have hu_arc : (H₁[idx]'hidx).1 ∈ (Finset.Ico b (cyclicFwd m a a')).image
                (fun r' ↦ (H₁[(a + r') % m]'(Nat.mod_lt _ hm₁)).1) :=
              Finset.mem_image.mpr ⟨r, Finset.mem_Ico.mpr ⟨by omega, hr2⟩, by simp [hmod_r]⟩
            rcases hEA with rfl | hadj
            · exact hvnp.1 hu_arc
            · exact hvnp.2 ⟨_, hu_arc, hadj⟩
          · by_cases hr3 : r < cyclicFwd m a a' + b
            · apply hvs1.1; right
              rw [mem_strataUnion_iff]
              refine ⟨r - cyclicFwd m a a', by omega, ?_⟩
              have hmod' : (a' + (r - cyclicFwd m a a')) % H₂.length =
                  (a + r) % H₂.length := by
                rw [hH₂_len]
                have h1' : (a + cyclicFwd m a a' + (r - cyclicFwd m a a')) % m =
                    (a' + (r - cyclicFwd m a a')) % m := by
                  rw [Nat.add_mod, add_cyclicFwd_mod hm₁, ← Nat.add_mod]
                have h2' : a + cyclicFwd m a a' + (r - cyclicFwd m a a') = a + r := by omega
                rw [← h1', h2']
              rw [hrange]
              simpa [u₂, hmod'] using mem_coneFiber_iff.mp hcf
            · exact Set.disjoint_left.mp hdisj8 hvs1
                ⟨hvs1.1, r, by rw [hH₂_len]; omega, by rw [hH₂_len]; exact hr_lt, hcf⟩
      exact ⟨fun h ↦ hcontra (Or.inl h), fun h ↦ hcontra (Or.inr h)⟩
    · right
      have hLgt : d < L := by omega
      have h1 := hmin_arc (L - 1) (by omega) (by omega) a₁ ha₁_lt
      have h2 := hmin_arc 1 (by omega) le_rfl ((a₁ + (L - 1)) % m) (Nat.mod_lt _ hm₁)
      have h3 := hmin_arc d hLgt (by omega) ((a₁ + m - d) % m) (Nat.mod_lt _ hm₁)
      have h4 := hmin_arc d hLgt (by omega) ((a₁ + L) % m) (Nat.mod_lt _ hm₁)
      let U4 : Finset ↥(V₁ : Set V) :=
        arcFiberUnion hm₁ D_fib a₁ (L - 1) ∪
        arcFiberUnion hm₁ D_fib ((a₁ + (L - 1)) % m) 1 ∪
        arcFiberUnion hm₁ D_fib ((a₁ + m - d) % m) d ∪
        arcFiberUnion hm₁ D_fib ((a₁ + L) % m) d
      have hD_sub_U4 : D ⊆ U4.image Subtype.val := by
        intro v hv
        obtain ⟨hv₁, hv₂⟩ := hD_V₂_mem v hv
        obtain ⟨_, r, hr_lo, hr_hi, hvr⟩ := hD_s1 v hv hv₁ hv₂
        rw [hH₂_len] at hr_hi
        have hDf := (hfib_iff ⟨⟨v, hv₁⟩, hv₂⟩
          ⟨(a + r) % H₂.length, Nat.mod_lt _ hH₂_pos⟩).mp hvr
        set off := 2 * j₃ * b + r
        have hmod_off : (a + r) % m = (a₁ + m - d + off) % m := by
          calc (a + r) % m
              = (a₁ + m - d + 2 * j₃ * b + r) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (a₁ + m - d + off) % m := by congr 1; omega
        refine Finset.mem_image.mpr ⟨⟨v, hv₁⟩, ?_, rfl⟩
        simp only [U4, Finset.mem_union, mem_arcFiberUnion_iff]
        by_cases hc1 : off < d
        · left; right
          refine ⟨off, hc1, ?_⟩
          have hm' : ((a₁ + m - d) % m + off) % m = (a + r) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hmod_off]
          simpa [m, hm', hH₂_len] using hDf
        · by_cases hc2 : off < d + (L - 1)
          · left; left; left
            refine ⟨off - d, by omega, ?_⟩
            have hm' : (a₁ + (off - d)) % m = (a + r) % m := by
              rw [hmod_off]
              have hsum : a₁ + m - d + off = m + (a₁ + (off - d)) := by omega
              rw [hsum, Nat.add_mod_left]
            simpa [m, hm', hH₂_len] using hDf
          · by_cases hc3 : off = d + (L - 1)
            · left; left; right
              refine ⟨0, by omega, ?_⟩
              have hm' : (a₁ + (L - 1)) % m = (a + r) % m := by
                rw [hmod_off]
                have hsum : a₁ + m - d + off = m + (a₁ + (L - 1)) := by omega
                rw [hsum, Nat.add_mod_left]
              simpa [m, hm', hH₂_len] using hDf
            · right
              refine ⟨off - (d + L), by omega, ?_⟩
              have hm' : ((a₁ + L) % m + (off - (d + L))) % m = (a + r) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod_off]
                have hsum : a₁ + m - d + off = m + (a₁ + L + (off - (d + L))) := by omega
                rw [hsum, Nat.add_mod_left]
              simpa [m, hm', hH₂_len] using hDf
      have hcard_D : D.card ≤ U4.card :=
        (Finset.card_le_card hD_sub_U4).trans Finset.card_image_le
      have hU4_card : U4.card ≤
          (arcFiberUnion hm₁ D_fib a₁ (L - 1)).card +
          (arcFiberUnion hm₁ D_fib ((a₁ + (L - 1)) % m) 1).card +
          (arcFiberUnion hm₁ D_fib ((a₁ + m - d) % m) d).card +
          (arcFiberUnion hm₁ D_fib ((a₁ + L) % m) d).card := by
        have := Finset.card_union_le
          (arcFiberUnion hm₁ D_fib a₁ (L - 1) ∪
            arcFiberUnion hm₁ D_fib ((a₁ + (L - 1)) % m) 1 ∪
            arcFiberUnion hm₁ D_fib ((a₁ + m - d) % m) d)
          (arcFiberUnion hm₁ D_fib ((a₁ + L) % m) d)
        have := Finset.card_union_le
          (arcFiberUnion hm₁ D_fib a₁ (L - 1) ∪
            arcFiberUnion hm₁ D_fib ((a₁ + (L - 1)) % m) 1)
          (arcFiberUnion hm₁ D_fib ((a₁ + m - d) % m) d)
        have := Finset.card_union_le
          (arcFiberUnion hm₁ D_fib a₁ (L - 1))
          (arcFiberUnion hm₁ D_fib ((a₁ + (L - 1)) % m) 1)
        dsimp only [U4]
        omega
      have hV₂_le_n : V₂.card ≤ Fintype.card V :=
        (Finset.card_le_univ V₂).trans hcardV₁
      omega
  · right
    let D₁ : Finset ↥(V₁ : Set V) :=
      D.attach.image fun ⟨v, hv⟩ ↦ ⟨v, (hD_V₂_mem v hv).1⟩
    have hdisj_arc : Disjoint D₁ (arcFiberUnion hm₁ D_fib a₁ L) := by
      rw [Finset.disjoint_left]
      intro x hxD hxA
      rcases Finset.mem_image.mp hxD with ⟨⟨v, hvD⟩, _, rfl⟩
      obtain ⟨hv₁, hv₂⟩ := hD_V₂_mem v hvD
      have hvs2 := hD_s2 v hvD hv₁ hv₂
      rw [mem_arcFiberUnion_iff] at hxA
      obtain ⟨r, hrL, hxr⟩ := hxA
      set r' := d - 2 * j₃ * b + r
      have hmod_r' : (a + r') % m = (a₁ + r) % m := by
        calc (a + r') % m
            = (a₁ + m - d + 2 * j₃ * b + (d - 2 * j₃ * b + r)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (m + (a₁ + r)) % m := by congr 1; omega
          _ = (a₁ + r) % m := Nat.add_mod_left _ _
      have hcf : (⟨⟨v, hv₁⟩, hv₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈
          coneFiber G₂ {z | z ∈ H₂}
            (H₂[(a + r') % H₂.length]'(Nat.mod_lt _ hH₂_pos)) :=
        (hfib_iff ⟨⟨v, hv₁⟩, hv₂⟩ ⟨(a + r') % H₂.length, Nat.mod_lt _ hH₂_pos⟩).mpr
          (by simpa [m, hH₂_len, hmod_r'] using hxr)
      exact Set.disjoint_left.mp hdisj8
        ⟨hvs2.1, r', by omega, by rw [hH₂_len]; omega, hcf⟩ hvs2
    have hD₁_card : D₁.card = D.card := by
      rw [Finset.card_image_of_injective _
          (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg (fun x : ↥(V₁ : Set V) ↦ x.1) h)),
        Finset.card_attach]
    have hsubV₂ : D₁ ∪ arcFiberUnion hm₁ D_fib a₁ L ⊆ V₂ := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨v, hvD⟩, _, rfl⟩
        exact (hD_V₂_mem v hvD).2
      · rw [mem_arcFiberUnion_iff] at h2
        obtain ⟨_, _, hxD⟩ := h2
        exact hD_fib_sub _ _ hxD
    have hsum_le : D₁.card + (arcFiberUnion hm₁ D_fib a₁ L).card ≤ V₂.card := by
      rw [← Finset.card_union_of_disjoint hdisj_arc]
      exact Finset.card_le_card hsubV₂
    have hV₂_le_n : V₂.card ≤ Fintype.card V :=
      (Finset.card_le_univ V₂).trans hcardV₁
    omega

/-- Property 1–2 soundness of `timedFlatMap (branchForHeight ...)` with abstract `V₁, H₁, layers`
parameters so elaboration and `isDefEq` never unfold `timedReachable`/`timedBFSLayers`. -/
private lemma branchForHeight_pair_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t K_strata : ℕ} (ht : 4 ≤ t) (hK : 1 ≤ K_strata)
    (I₀ X₀ X₁ V₁ : Finset V) (H₁ : List ↥(V₁ : Set V)) (hm₁ : 0 < H₁.length)
    (layers : List (Finset ↥(V₁ : Set V)))
    (hX₀_sub_base : closedNbhdFinset G I₀ ⊆ X₀)
    (hH₁_short : IsShortestLongHole (G.induce (V₁ : Set V)) t H₁)
    (hH₁_gt : max (2 * t + 8) (6 * (2 * (4 * K_strata + 1) * K_strata)) < H₁.length)
    (hH₁_conn : ((G.induce (V₁ : Set V)).induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected)
    (hG₁_conn : (G.induce (V₁ : Set V)).Connected)
    (hattach₁ : ∀ v : ↥(V₁ : Set V), v ∉ H₁ →
      ∃ a < H₁.length, ∀ i : Fin H₁.length, (G.induce (V₁ : Set V)).Adj v H₁[i] →
        cyclicFwd H₁.length a i.val < 3)
    (hbfs_len : layers.length = K_strata + 1)
    (hbfs_spec : ∀ k (hk : k ≤ K_strata) (v : ↥(V₁ : Set V)),
      v ∈ layers[k]'(by omega) ↔
        v ∈ bfsLayer (G.induce (V₁ : Set V)) (H₁.toFinset : Set ↥(V₁ : Set V)) k)
    (hV₁_closed_base : ∀ u ∈ V₁, ∀ w : V, w ∉ X₀ → w ∉ X₁ → G.Adj u w → w ∈ V₁) :
    let b := 4 * K_strata + 1
    let d := 2 * b * K_strata
    ∀ p ∈ (timedFlatMap (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ layers)
        (List.range' 1 K_strata)).ret,
      p.2 = I₀ ∧
      closedNbhdFinset G p.2 ⊆ p.1 ∧
      ∀ D : Finset V, D.Nonempty → (∀ v ∈ D, v ∉ p.1) → (G.induce (D : Set V)).Connected →
        (∀ u ∈ D, ∀ w : V, w ∉ p.1 → G.Adj u w → w ∈ D) →
        (∃ H : List V, IsHoleList G t H ∧ ∀ u ∈ H, ∀ v ∈ D, v ≠ u ∧ ¬ G.Adj u v) ∨
        6 * D.card ≤ 5 * Fintype.card V := by
  intro b d p hp
  let G₁ := G.induce (V₁ : Set V)
  let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
  have hH₁ne : (H₁set : Set ↥(V₁ : Set V)).Nonempty := by
    obtain ⟨⟨z, hz⟩⟩ := hH₁_conn.nonempty; exact ⟨z, hz⟩
  rw [timedFlatMap_ret, List.mem_flatMap] at hp
  obtain ⟨h', hh'_mem, hp_h'⟩ := hp
  rw [List.mem_range'] at hh'_mem
  obtain ⟨kh, hkh, rfl⟩ := hh'_mem
  simp only [one_mul] at hp_h'
  set h'' := 1 + kh
  have hh'1 : 1 ≤ h'' := by omega
  have hh'K : h'' ≤ K_strata := by omega
  obtain ⟨hH₁V₂, hV₂_eq, hV₂_iff, hH₂_len, hH₂_short, hattach₂, hH₂_set, hlayers₂, hcov_raw⟩ :=
    longHole_prefix_setup (G := G) hH₁_short hH₁_conn hattach₁ layers (h' := h'') hh'1 (by omega)
      (fun j hj z ↦ hbfs_spec j (by omega) z)
  have hcones := timedCones_spec (G := G₁) (Hset := H₁set) hH₁_conn layers hh'1 (by omega)
    (fun j hj z ↦ hbfs_spec j (by omega) z)
  let V₂ : Finset ↥(V₁ : Set V) := (Finset.range h'').biUnion fun k ↦
    if hk : k < layers.length then layers[k]'hk else ∅
  let H₂ : List ↥(V₂ : Set ↥(V₁ : Set V)) := H₁.attach.map fun ⟨z, hz⟩ ↦ ⟨z, hH₁V₂ z hz⟩
  let cones := (timedCones G₁ H₁set layers h'').ret
  let D_fib : Fin H₁.length → Finset ↥(V₁ : Set V) := fun i ↦
    V₂.filter fun v ↦ H₁[i] ∈ cones v
  have hcov : ∀ v ∈ V₂, ∃ i : Fin H₁.length, v ∈ D_fib i := fun v hv ↦ by
    obtain ⟨i, hi⟩ := hcov_raw v hv
    exact ⟨i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
  have harc := timedFindMinHeavyArc_spec hm₁ D_fib V₂ hcov
  let a₁ := (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.1
  let L := (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.2
  have hX₂_eq : layers.getD h'' ∅ = layers[h'']'(by omega) := by
    simp [show h'' < layers.length by omega]
  have hp_mem := (mem_branchForHeight_ret_iff (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ layers h''
    p).mp hp_h'
  dsimp only at hp_mem
  rw [hV₂_eq] at hp_mem
  obtain ⟨j₃, hj₃, j₄, hj₄, hp_eq⟩ := hp_mem
  let m := H₁.length
  let a := (a₁ + m - d + 2 * j₃ * b) % m
  let a' := (a₁ + L + 2 * j₄ * b) % m
  have hp_form :
      p.2 = I₀ ∧ X₀ ⊆ p.1 ∧ X₁ ⊆ p.1 ∧
      (layers.getD h'' ∅).image Subtype.val ⊆ p.1 ∧
      (arcFiberUnion hm₁ D_fib a b).image Subtype.val ⊆ p.1 ∧
      (arcFiberUnion hm₁ D_fib a' b).image Subtype.val ⊆ p.1 ∧
      (L ≤ d → closedNbhdFinset G
        ((Finset.Ico b (cyclicFwd m a a')).image
          fun r ↦ (H₁[(a + r) % m]'(Nat.mod_lt _ hm₁)).1) ⊆ p.1) := by
    rw [hp_eq]
    split_ifs with hLd
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩
      · intro z hz; simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))
      · intro z hz; simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hz))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inr hz)
      · intro z hz; simp only [Finset.mem_union]; exact Or.inr hz
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun h ↦ absurd h hLd⟩
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hz))
      · intro z hz; simp only [Finset.mem_union]; exact Or.inl (Or.inr hz)
      · intro z hz; simp only [Finset.mem_union]; exact Or.inr hz
  obtain ⟨hp2, hX₀_sub, hX₁_sub, hX₂_sub, hX₃_sub, hX₄_sub, hX₅_sub⟩ := hp_form
  clear hp_eq
  refine ⟨hp2, by rw [hp2]; exact hX₀_sub_base.trans hX₀_sub, fun D hDne hDsub hDconn _ ↦ ?_⟩
  have hV₁_closed : ∀ u ∈ V₁, ∀ w : V, w ∉ p.1 → G.Adj u w → w ∈ V₁ := fun u hu w hwp hadj ↦
    hV₁_closed_base u hu w (fun hx0 ↦ hwp (hX₀_sub hx0)) (fun hx1 ↦ hwp (hX₁_sub hx1)) hadj
  rcases component_subset_or_disjoint hDconn hDsub hV₁_closed with hD_V₁ | hD_disj_V₁
  · let V₂V : Finset V := V₂.image Subtype.val
    have hV₂V_closed : ∀ u ∈ V₂V, ∀ w : V, w ∉ p.1 → G.Adj u w → w ∈ V₂V := by
      intro u hu w hwp hadj
      rcases Finset.mem_image.mp hu with ⟨u₁, hu₁V₂, rfl⟩
      have hwV₁ : w ∈ V₁ := hV₁_closed u₁.1 u₁.2 w hwp hadj
      obtain ⟨j, hj, hu₁_lay⟩ := (hV₂_iff u₁).mp hu₁V₂
      obtain ⟨r, hw_lay⟩ := exists_bfsLayer_of_connected hG₁_conn hH₁ne ⟨w, hwV₁⟩
      have hr_le : r ≤ j + 1 := bfsLayer_adj_le_succ hu₁_lay hw_lay hadj
      have hr_ne : r ≠ h'' := by
        intro hreq; subst hreq
        have hw_L : ⟨w, hwV₁⟩ ∈ layers[h'']'(by omega) :=
          (hbfs_spec h'' (by omega) _).mpr hw_lay
        rw [← hX₂_eq] at hw_L
        exact hwp (hX₂_sub (Finset.mem_image.mpr ⟨⟨w, hwV₁⟩, hw_L, rfl⟩))
      exact Finset.mem_image.mpr ⟨⟨w, hwV₁⟩, (hV₂_iff _).mpr ⟨r, by omega, hw_lay⟩, rfl⟩
    rcases component_subset_or_disjoint hDconn hDsub hV₂V_closed with hD_V₂ | hD_disj_V₂
    · have hH₂_val : ∀ i : Fin H₂.length, H₂[i].1 = H₁[i.val]'(hH₂_len ▸ i.isLt) := fun i ↦ by
        simp [H₂]
      have hfib_iff : ∀ (v : ↥(V₂ : Set ↥(V₁ : Set V))) (idx : Fin H₂.length),
          v ∈ coneFiber (G₁.induce (V₂ : Set ↥(V₁ : Set V))) {z | z ∈ H₂} H₂[idx] ↔
            v.1 ∈ D_fib ⟨idx.val, hH₂_len ▸ idx.isLt⟩ := by
        intro v idx
        rw [mem_coneFiber_iff, hH₂_set]
        simp only [D_fib, Finset.mem_filter]
        have hc := hcones.2 v H₂[idx]
        rw [hH₂_val idx] at hc
        exact ⟨fun h ↦ ⟨v.2, hc.mpr h⟩, fun h ↦ hc.mp h.2⟩
      exact branchForHeight_pair_sound_in_V2 ht hK V₁ H₁ hm₁ hH₁_short hH₁_gt h'' hh'1 hh'K
        V₂ H₂ hH₂_len hH₂_val hH₂_short hattach₂ hlayers₂ D_fib
        (fun _ _ hx ↦ (Finset.mem_filter.mp hx).1) hfib_iff
        a₁ L harc.2.1 harc.2.2.1 harc.2.2.2.1 harc.2.2.2.2.1 harc.2.2.2.2.2
        j₃ j₄ hj₃ hj₄ p.1 D hDne hDsub hDconn hD_V₂ hX₃_sub hX₄_sub hX₅_sub
    · left
      refine ⟨H₁.map Subtype.val,
        isHoleList_map_val_iff.mpr (isShortestLongHole_iff.mp hH₁_short).1,
        fun u hu v hv ↦ ?_⟩
      obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hu
      have hv₁ : v ∈ V₁ := hD_V₁ hv
      have hv_nV₂ : ⟨v, hv₁⟩ ∉ V₂ := fun hmV₂ ↦
        Finset.disjoint_left.mp hD_disj_V₂ hv (Finset.mem_image.mpr ⟨⟨v, hv₁⟩, hmV₂, rfl⟩)
      have hu₁_lay0 : u₁ ∈ bfsLayer G₁ (H₁set : Set ↥(V₁ : Set V)) 0 := by
        rw [bfsLayer_zero]; exact List.mem_toFinset.mpr hu₁
      obtain ⟨r, hr⟩ := exists_bfsLayer_of_connected hG₁_conn hH₁ne ⟨v, hv₁⟩
      have hr_ge : h'' ≤ r := by
        by_contra hlt; exact hv_nV₂ ((hV₂_iff _).mpr ⟨r, by omega, hr⟩)
      have hr_ne : r ≠ h'' := by
        intro hreq; subst hreq
        have hw_L : ⟨v, hv₁⟩ ∈ layers[h'']'(by omega) :=
          (hbfs_spec h'' (by omega) _).mpr hr
        rw [← hX₂_eq] at hw_L
        exact hDsub v hv (hX₂_sub (Finset.mem_image.mpr ⟨⟨v, hv₁⟩, hw_L, rfl⟩))
      refine ⟨fun heq ↦ ?_, fun hadj ↦ ?_⟩
      · have hv_eq : (⟨v, hv₁⟩ : ↥(V₁ : Set V)) = u₁ := Subtype.ext heq
        rw [hv_eq] at hr
        exact Set.disjoint_left.mp (disjoint_bfsLayer (show r ≠ 0 by omega)) hr hu₁_lay0
      · have := bfsLayer_adj_le_succ hu₁_lay0 hr hadj; omega
  · left
    refine ⟨H₁.map Subtype.val,
      isHoleList_map_val_iff.mpr (isShortestLongHole_iff.mp hH₁_short).1,
      fun u hu v hv ↦ ?_⟩
    obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hu
    refine ⟨fun heq ↦ Finset.disjoint_left.mp hD_disj_V₁ hv (heq ▸ u₁.2), fun hadj ↦ ?_⟩
    exact Finset.disjoint_left.mp hD_disj_V₁ hv (hV₁_closed u₁.1 u₁.2 v (hDsub v hv) hadj)

/-- Length, time, and Property 1–2 soundness of `branchForI0`. -/
private lemma branchForI0_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) {t K_strata : ℕ} (ht : 4 ≤ t) (hK : 1 ≤ K_strata)
    (I₀ : Finset V) :
    let res := branchForI0 rep t K_strata I₀
    res.ret.length ≤ K_strata ^ 3 + 1 ∧
    res.time ≤
      (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
        (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4 ∧
    ∀ p ∈ res.ret,
      p.2 = I₀ ∧
      closedNbhdFinset G p.2 ⊆ p.1 ∧
      ∀ D : Finset V, D.Nonempty → (∀ v ∈ D, v ∉ p.1) → (G.induce (D : Set V)).Connected →
        (∀ u ∈ D, ∀ w : V, w ∉ p.1 → G.Adj u w → w ∈ D) →
        (∃ H : List V, IsHoleList G t H ∧ ∀ u ∈ H, ∀ v ∈ D, v ≠ u ∧ ¬ G.Adj u v) ∨
        6 * D.card ≤ 5 * Fintype.card V := by
  let b := 4 * K_strata + 1
  let d := 2 * b * K_strata
  let X₀ : Finset V := closedNbhdFinset G I₀
  let V₀ : Finset V := Finset.univ \ X₀
  let G₀ := G.induce (V₀ : Set V)
  have hrep₀_t := rep.induceFinset_time_le V₀
  let rep₀ := (rep.induceFinset V₀).ret
  have hfh := lemma_find_hole rep₀ ht
  have hcardV₀ : Fintype.card ↥(V₀ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
  have hE₀ : G₀.edgeFinset.card ≤ Fintype.card V * Fintype.card V :=
    (card_edgeFinset_le_sq G₀).trans (Nat.mul_le_mul hcardV₀ hcardV₀)
  have hfh_time : (findShortestLongHole rep₀ t).time ≤
      (4 * t ^ 2 + 16 * t + 36) * (Fintype.card V + 3) ^ (t + 3) := by
    have h1 : (Fintype.card ↥(V₀ : Set V) + 1) ^ t ≤ (Fintype.card V + 3) ^ t :=
      Nat.pow_le_pow_left (by omega) t
    have h2 : Fintype.card ↥(V₀ : Set V) + G₀.edgeFinset.card + 1 ≤ (Fintype.card V + 3) ^ 3 := by
      have : (Fintype.card V + 3) ^ 3 =
          (Fintype.card V + 3) * ((Fintype.card V + 3) * (Fintype.card V + 3)) := by ring
      nlinarith
    have hmul := Nat.mul_le_mul h1 h2
    rw [← pow_add] at hmul
    have hmul' := Nat.mul_le_mul_left (4 * t ^ 2 + 16 * t + 36) hmul
    calc (findShortestLongHole rep₀ t).time
        ≤ (4 * t ^ 2 + 16 * t + 36) * ((Fintype.card ↥(V₀ : Set V) + 1) ^ t *
            (Fintype.card ↥(V₀ : Set V) + G₀.edgeFinset.card + 1)) := by
          simpa [mul_assoc] using hfh.1
      _ ≤ _ := hmul'
  have hpow4 : (Fintype.card V + 3) ^ 4 =
      (Fintype.card V + 3) * (Fintype.card V + 3) ^ 3 := by ring
  have hpow3 : (Fintype.card V + 3) ^ 3 =
      (Fintype.card V + 3) * ((Fintype.card V + 3) * (Fintype.card V + 3)) := by ring
  dsimp only
  cases hopt : (findShortestLongHole rep₀ t).ret with
  | none =>
    obtain ⟨hret, htime⟩ := branchForI0_of_none rep t K_strata I₀ hopt
    rw [hret, htime]
    have hnohole : ¬ HasLongHole G₀ t := by simpa [hopt] using hfh.2
    have hgy := gyarfas_balanced_separator_spec rep₀ ht
    set Q₀ := (findGyarfasSeparator rep₀ t).ret
    have hgy_t : (findGyarfasSeparator rep₀ t).time ≤ 10 * (Fintype.card V + 3) ^ 4 := by
      have h1 := hgy.1
      have h2 : Fintype.card ↥(V₀ : Set V) * (5 * Fintype.card ↥(V₀ : Set V) +
            2 * G₀.edgeFinset.card + 8) + 8 ≤
          8 * (Fintype.card V + 3) ^ 3 := by nlinarith
      have h3 : Fintype.card ↥(V₀ : Set V) + 2 ≤ Fintype.card V + 3 := by omega
      have h4 := Nat.mul_le_mul h3 h2
      nlinarith
    refine ⟨by simp, ?_, fun p hp ↦ ?_⟩
    · have hfh40 : (findShortestLongHole rep₀ t).time ≤
          (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) :=
        hfh_time.trans (Nat.mul_le_mul_right _ (by omega))
      have hK20 : 20 * (Fintype.card V + 3) ^ 4 ≤
          (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4 :=
        Nat.mul_le_mul_right _ (by omega)
      change Fintype.card V * Fintype.card V + 1 +
          ((rep.induceFinset V₀).time +
            ((findShortestLongHole rep₀ t).time +
              ((findGyarfasSeparator rep₀ t).time + (Fintype.card V * Fintype.card V + 1)))) ≤ _
      nlinarith
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨rfl, Finset.subset_union_left, fun D _ hDsub hDconn _ ↦ Or.inr ?_⟩
      have hD_V₀ : ∀ v ∈ D, v ∈ V₀ := fun v hv ↦ by
        have hvx := hDsub v hv
        simp only [Finset.mem_union, not_or] at hvx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvx.1⟩
      let D₀ : Finset ↥(V₀ : Set V) := D.attach.image fun ⟨v, hv⟩ ↦ ⟨v, hD_V₀ v hv⟩
      have hD₀_card : D₀.card = D.card := by
        rw [Finset.card_image_of_injective _
            (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg (fun x : ↥(V₀ : Set V) ↦ x.1) h)),
          Finset.card_attach]
      have hD₀_conn : (G₀.induce (D₀ : Set ↥(V₀ : Set V))).Connected := by
        let e : G.induce (D : Set V) →g G₀.induce (D₀ : Set ↥(V₀ : Set V)) :=
          ⟨fun x ↦ ⟨⟨x.1, hD_V₀ x.1 x.2⟩,
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)⟩,
            fun h ↦ h⟩
        obtain ⟨⟨d₀, hd₀⟩⟩ := hDconn.nonempty
        rw [connected_iff]
        refine ⟨fun a b ↦ ?_, ⟨e ⟨d₀, hd₀⟩⟩⟩
        have haD : a.1.1 ∈ D := by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp a.2) with ⟨⟨v, hv⟩, _, heq⟩
          exact (congrArg (fun x : ↥(V₀ : Set V) ↦ x.1) heq) ▸ hv
        have hbD : b.1.1 ∈ D := by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp b.2) with ⟨⟨v, hv⟩, _, heq⟩
          exact (congrArg (fun x : ↥(V₀ : Set V) ↦ x.1) heq) ▸ hv
        obtain ⟨q⟩ := hDconn ⟨a.1.1, haD⟩ ⟨b.1.1, hbD⟩
        exact ⟨q.map e⟩
      have hD₀_nQ : ∀ v ∈ D₀, ∀ q ∈ Q₀, v ≠ q ∧ ¬ G₀.Adj q v := by
        intro v hv q hq
        rcases Finset.mem_image.mp hv with ⟨⟨z, hzD⟩, _, rfl⟩
        have hzx := hDsub z hzD
        simp only [Finset.mem_union, mem_closedNbhdFinset_iff, Finset.mem_image, not_or] at hzx
        exact ⟨fun heq ↦ hzx.2.1 ⟨q, hq, (congrArg Subtype.val heq).symm⟩,
          fun hadj ↦ hzx.2.2 ⟨q.1, ⟨q, hq, rfl⟩, hadj⟩⟩
      have hhalf := hgy.2.2 hnohole D₀ hD₀_conn hD₀_nQ
      omega
  | some H₀ =>
    have hH₀_short : IsShortestLongHole G₀ t H₀ := by simpa [hopt] using hfh.2
    by_cases hshort : H₀.length ≤ max (2 * t + 8) (6 * d)
    · obtain ⟨hret, htime⟩ := branchForI0_of_short rep t K_strata I₀ hopt hshort
      rw [hret, htime]
      refine ⟨by simp, ?_, fun p hp ↦ ?_⟩
      · have hfh40 : (findShortestLongHole rep₀ t).time ≤
            (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) :=
          hfh_time.trans (Nat.mul_le_mul_right _ (by omega))
        have hK20 : 20 * (Fintype.card V + 3) ^ 4 ≤
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4 :=
          Nat.mul_le_mul_right _ (by omega)
        change Fintype.card V * Fintype.card V + 1 +
            ((rep.induceFinset V₀).time +
              ((findShortestLongHole rep₀ t).time + (Fintype.card V * Fintype.card V + 1))) ≤ _
        nlinarith
      · simp only [List.mem_singleton] at hp
        subst hp
        refine ⟨rfl, Finset.subset_union_left, fun D _ hDsub _ _ ↦ Or.inl ?_⟩
        refine ⟨H₀.map Subtype.val,
          isHoleList_map_val_iff.mpr (isShortestLongHole_iff.mp hH₀_short).1,
          fun u hu v hv ↦ ?_⟩
        have hvx := hDsub v hv
        simp only [Finset.mem_union, mem_closedNbhdFinset_iff, List.mem_toFinset, not_or] at hvx
        exact ⟨fun heq ↦ hvx.2.1 (heq ▸ hu), fun hadj ↦ hvx.2.2 ⟨u, hu, hadj⟩⟩
    · have hm : 0 < H₀.length := by omega
      let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
      let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
      let X₁₀ : Finset ↥(V₀ : Set V) :=
        Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, G₀.Adj u v
      let X₁ : Finset V := X₁₀.image Subtype.val
      have hreach := timedReachable_spec rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)
      let V₁₀ := (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).ret
      let V₁ : Finset V := V₁₀.image Subtype.val
      obtain ⟨hsub, hV₁_sub_V₀, hH₁_nd, hH₁_short, hH₁_conn, hG₁_conn, hattach₁⟩ :=
        longHole_component_setup (G := G) rep₀ ht hH₀_short (by omega)
      obtain ⟨hret, htime⟩ := branchForI0_of_long rep t K_strata I₀ hopt hshort hm hsub
      rw [hret, htime]
      let H₁ : List ↥(V₁ : Set V) := H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub v hv⟩
      have hH₁_len : H₁.length = H₀.length := by simp [H₁]
      have hm₁ : 0 < H₁.length := by omega
      let G₁ := G.induce (V₁ : Set V)
      let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
      have hH₁ne : (H₁set : Set ↥(V₁ : Set V)).Nonempty := by
        obtain ⟨⟨z, hz⟩⟩ := hH₁_conn.nonempty; exact ⟨z, hz⟩
      have hbfs := timedBFSLayers_spec hG₁_conn hH₁ne K_strata
      obtain ⟨hbfs_t, hbfs_len, hbfs_spec⟩ := hbfs
      set layers := (timedBFSLayers G₁ H₁set K_strata).ret
      have hfm_le : ∀ (f : ℕ → TimeM ℕ (List (Finset V × Finset V))),
          (∀ h' ∈ List.range' 1 K_strata,
            (f h').ret.length = K_strata * K_strata ∧
            (f h').time ≤ (K_strata * K_strata + K_strata + 5) * (Fintype.card V + 3) ^ 3) →
          (timedFlatMap f (List.range' 1 K_strata)).ret.length ≤ K_strata ^ 3 + 1 ∧
          (timedFlatMap f (List.range' 1 K_strata)).time ≤
            K_strata * ((K_strata * K_strata + K_strata + 5) * (Fintype.card V + 3) ^ 3 +
              K_strata * K_strata + 1) + 1 := by
        intro f hf
        refine ⟨?_, ?_⟩
        · rw [timedFlatMap_ret, List.length_flatMap]
          have hmap_le : ∀ x ∈ (List.range' 1 K_strata).map (fun h' ↦ (f h').ret.length),
              x ≤ K_strata * K_strata := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨h', hh', rfl⟩
            exact le_of_eq (hf h' hh').1
          have hsum := List.sum_le_length_nsmul _ (K_strata * K_strata) hmap_le
          simp only [List.length_map, List.length_range', smul_eq_mul] at hsum
          have hcube : K_strata * (K_strata * K_strata) = K_strata ^ 3 := by ring
          omega
        · have ht := timedFlatMap_time_le f (List.range' 1 K_strata)
            (B := (K_strata * K_strata + K_strata + 5) * (Fintype.card V + 3) ^ 3)
            (L := K_strata * K_strata)
            (fun h' hh' ↦ (hf h' hh').2)
            (fun h' hh' ↦ le_of_eq (hf h' hh').1)
          rwa [List.length_range'] at ht
      have hcardV₁ : Fintype.card ↥(V₁ : Set V) ≤ Fintype.card V := Fintype.card_subtype_le _
      have hreach_t : (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).time ≤
          4 * (Fintype.card V + 3) ^ 2 := by
        have h1 := hreach.1
        have h2 : (G.induce (V₀ : Set V)).edgeFinset.card ≤ Fintype.card V * Fintype.card V := hE₀
        have hsq : 4 * (Fintype.card V + 3) ^ 2 =
            4 * (Fintype.card V * Fintype.card V) + 24 * Fintype.card V + 36 := by ring
        omega
      have hbfs_t' : (timedBFSLayers G₁ H₁set K_strata).time ≤
          (K_strata + 1) * (Fintype.card V * Fintype.card V + 2) + 1 := by
        have h1 : (timedBFSLayers G₁ H₁set K_strata).time ≤
            (K_strata + 1) * (Fintype.card ↥(V₁ : Set V) * Fintype.card ↥(V₁ : Set V) + 2) + 1 :=
          hbfs_t
        have hsq := Nat.mul_le_mul hcardV₁ hcardV₁
        have hmul := Nat.mul_le_mul_left (K_strata + 1) (show
          Fintype.card ↥(V₁ : Set V) * Fintype.card ↥(V₁ : Set V) + 2 ≤
            Fintype.card V * Fintype.card V + 2 by omega)
        omega
      refine ⟨?_, ?_, ?_⟩
      · refine (hfm_le _ fun h' hh' ↦ ?_).1
        rw [List.mem_range'] at hh'
        obtain ⟨k, hk, rfl⟩ := hh'
        exact branchForHeight_bounds (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ hH₁_nd layers
          (by omega) (by omega) hH₁_conn (fun j hj z ↦ hbfs_spec j (by omega) z) (by omega)
      · refine le_trans
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (Nat.add_le_add_left (hfm_le _ fun h' hh' ↦ by
              rw [List.mem_range'] at hh'
              obtain ⟨k, hk, rfl⟩ := hh'
              exact branchForHeight_bounds (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ hH₁_nd layers
                (by omega) (by omega) hH₁_conn (fun j hj z ↦ hbfs_spec j (by omega) z)
                (by omega)).2 _) _) _) _) _) _) ?_
        have hK3 : K_strata * (K_strata * K_strata) = K_strata ^ 3 := by ring
        have hK2 : K_strata * K_strata = K_strata ^ 2 := by ring
        have hge1_3 : 1 ≤ (Fintype.card V + 3) ^ 3 := Nat.one_le_pow _ _ (by omega)
        have h2pow3_le4 : 2 * (Fintype.card V + 3) ^ 3 ≤ (Fintype.card V + 3) ^ 4 := by
          have h1 : 2 * (Fintype.card V + 3) ^ 3 ≤
              (Fintype.card V + 3) * (Fintype.card V + 3) ^ 3 :=
            Nat.mul_le_mul_right _ (by omega)
          rwa [← hpow4] at h1
        have hfm_bound4 : K_strata * ((K_strata * K_strata + K_strata + 5) *
              (Fintype.card V + 3) ^ 3 + K_strata * K_strata + 1) + 1 ≤
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata) * (Fintype.card V + 3) ^ 4 := by
          have hexp : K_strata * ((K_strata * K_strata + K_strata + 5) *
                (Fintype.card V + 3) ^ 3 + K_strata * K_strata + 1) + 1 =
              (K_strata ^ 3 + K_strata ^ 2 + 5 * K_strata) * (Fintype.card V + 3) ^ 3 +
                (K_strata ^ 3 + K_strata + 1) := by ring
          have htail : K_strata ^ 3 + K_strata + 1 ≤
              (K_strata ^ 3 + K_strata + 1) * (Fintype.card V + 3) ^ 3 :=
            Nat.le_mul_of_pos_right _ (by omega)
          have hsum3 : (K_strata ^ 3 + K_strata ^ 2 + 5 * K_strata) * (Fintype.card V + 3) ^ 3 +
                (K_strata ^ 3 + K_strata + 1) * (Fintype.card V + 3) ^ 3 ≤
              (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata) *
                (2 * (Fintype.card V + 3) ^ 3) := by
            have hlin : (K_strata ^ 3 + K_strata ^ 2 + 5 * K_strata) +
                  (K_strata ^ 3 + K_strata + 1) ≤
                (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata) * 2 := by omega
            have hm := Nat.mul_le_mul_right ((Fintype.card V + 3) ^ 3) hlin
            simpa [add_mul, mul_assoc] using hm
          have hstep4 := Nat.mul_le_mul_left (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata)
            h2pow3_le4
          omega
        have h2le4 : (Fintype.card V + 3) ^ 2 ≤ (Fintype.card V + 3) ^ 4 :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hsq_le_sq3 : Fintype.card V * Fintype.card V + 2 ≤ (Fintype.card V + 3) ^ 2 := by
          have : (Fintype.card V + 3) ^ 2 =
              Fintype.card V * Fintype.card V + 6 * Fintype.card V + 9 := by ring
          omega
        have hbfs_4 : (K_strata + 1) * (Fintype.card V * Fintype.card V + 2) + 1 ≤
            (K_strata + 2) * (Fintype.card V + 3) ^ 4 := by
          have h1 := Nat.mul_le_mul_left (K_strata + 1) (hsq_le_sq3.trans h2le4)
          have hge1 : 1 ≤ (Fintype.card V + 3) ^ 4 := Nat.one_le_pow _ _ (by omega)
          have hadd : (K_strata + 1) * (Fintype.card V + 3) ^ 4 + (Fintype.card V + 3) ^ 4 =
              (K_strata + 2) * (Fintype.card V + 3) ^ 4 := by ring
          omega
        have hfh40 : (findShortestLongHole rep₀ t).time ≤
            (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) :=
          hfh_time.trans (Nat.mul_le_mul_right _ (by omega))
        have hind4 : (rep.induceFinset V₀).time ≤ 4 * (Fintype.card V + 3) ^ 4 := by
          have h1 : (rep.induceFinset V₀).time ≤ (Fintype.card V + 1) ^ 2 + 1 := hrep₀_t
          have hge : 4 * (Fintype.card V + 3) ^ 2 ≤ 4 * (Fintype.card V + 3) ^ 4 :=
            Nat.mul_le_mul_left 4 h2le4
          have hsq1 : (Fintype.card V + 1) ^ 2 =
              Fintype.card V * Fintype.card V + 2 * Fintype.card V + 1 := by ring
          have hsq2 : 4 * (Fintype.card V + 3) ^ 2 =
              4 * (Fintype.card V * Fintype.card V) + 24 * Fintype.card V + 36 := by ring
          omega
        have hcoeff :
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata) * (Fintype.card V + 3) ^ 4 +
              (K_strata + 2) * (Fintype.card V + 3) ^ 4 + 10 * (Fintype.card V + 3) ^ 4 ≤
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4 := by
          have h1 : (K_strata ^ 3 + 2 * K_strata ^ 2 + 6 * K_strata) + (K_strata + 2) + 10 ≤
              K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20 := by omega
          have := Nat.mul_le_mul_right ((Fintype.card V + 3) ^ 4) h1
          simpa [add_mul] using this
        have hreach4 : 4 * (Fintype.card V + 3) ^ 2 ≤ 4 * (Fintype.card V + 3) ^ 4 :=
          Nat.mul_le_mul_left 4 h2le4
        have h2v : Fintype.card V * Fintype.card V + 1 ≤ (Fintype.card V + 3) ^ 4 :=
          (by omega : Fintype.card V * Fintype.card V + 1 ≤ Fintype.card V * Fintype.card V + 2)
            |>.trans (hsq_le_sq3.trans h2le4)
        change Fintype.card V * Fintype.card V + 1 +
            ((rep.induceFinset V₀).time +
              ((findShortestLongHole rep₀ t).time +
                (Fintype.card V * Fintype.card V + 1 +
                  ((timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).time +
                    ((timedBFSLayers G₁ H₁set K_strata).time + _))))) ≤ _
        omega
      · have hV₁_closed_base : ∀ u ∈ V₁, ∀ w : V, w ∉ X₀ → w ∉ X₁ → G.Adj u w → w ∈ V₁ := by
          intro u hu w hwx0 hwx1 hadj
          have hwV₀ : w ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwx0⟩
          have hw_nX₁₀ : ⟨w, hwV₀⟩ ∉ X₁₀ := fun h10 ↦
            hwx1 (Finset.mem_image.mpr ⟨⟨w, hwV₀⟩, h10, rfl⟩)
          rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
          have hru := (hreach.2 u₀).mp hu₀
          have hradj : (G₀.induce {z | decide (z ∉ X₁₀) = true}).Adj
              ⟨u₀, hru.2.1⟩ ⟨⟨w, hwV₀⟩, decide_eq_true hw_nX₁₀⟩ := hadj
          have hwV₁₀ : ⟨w, hwV₀⟩ ∈ V₁₀ := (hreach.2 ⟨w, hwV₀⟩).mpr
            ⟨hru.1, decide_eq_true hw_nX₁₀, hru.2.2.trans hradj.reachable⟩
          exact Finset.mem_image.mpr ⟨⟨w, hwV₀⟩, hwV₁₀, rfl⟩
        exact branchForHeight_pair_sound ht hK I₀ X₀ X₁ V₁ H₁ hm₁ layers subset_rfl
          hH₁_short (by dsimp only [b, d] at hshort; omega) hH₁_conn hG₁_conn hattach₁
          hbfs_len hbfs_spec hV₁_closed_base

/-! ### 2. Weight-Loss Guarantee (Property 3) and Claim 1 (`clm:set_X`) -/

/-- Property 3 weight-loss guarantee for `timedFlatMap (branchForHeight ...)` with abstract
`V₁, H₁, layers` parameters so elaboration never unfolds `timedReachable`/`timedBFSLayers`. -/
private lemma branchForHeight_exists_light [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {t : ℕ} (ht : 4 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ5 : β ≤ 1 / 5)
    (I' I₀ X₀ X₁ V₁ : Finset V) (H₁ : List ↥(V₁ : Set V)) (hm₁ : 0 < H₁.length)
    (layers : List (Finset ↥(V₁ : Set V)))
    (hX₀_disj : (X₀ \ I₀) ∩ I' = ∅)
    (hwX₁ : vertexSetWeight w (X₁ ∩ I') ≤ (β / 5) * vertexSetWeight w I')
    (hlightV₁ : ∀ v ∈ V₁, ¬ IsGammaHeavy G w (β ^ 3 / (1000 * (t : ℝ))) I' v)
    (hH₁_short : IsShortestLongHole (G.induce (V₁ : Set V)) t H₁)
    (hH₁_gt : max (2 * t + 8)
      (6 * (2 * (4 * Nat.ceil (5 / β) + 1) * Nat.ceil (5 / β))) < H₁.length)
    (hH₁_conn : ((G.induce (V₁ : Set V)).induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected)
    (hattach₁ : ∀ v : ↥(V₁ : Set V), v ∉ H₁ →
      ∃ a < H₁.length, ∀ i : Fin H₁.length, (G.induce (V₁ : Set V)).Adj v H₁[i] →
        cyclicFwd H₁.length a i.val < 3)
    (hbfs_len : layers.length = Nat.ceil (5 / β) + 1)
    (hbfs_spec : ∀ k (hk : k ≤ Nat.ceil (5 / β)) (v : ↥(V₁ : Set V)),
      v ∈ layers[k]'(by omega) ↔
        v ∈ bfsLayer (G.induce (V₁ : Set V)) (H₁.toFinset : Set ↥(V₁ : Set V)) k) :
    let K := Nat.ceil (5 / β)
    let b := 4 * K + 1
    let d := 2 * b * K
    ∃ X : Finset V,
      (X, I₀) ∈ (timedFlatMap (branchForHeight (G := G) K b d I₀ X₀ X₁ V₁ H₁ hm₁ layers)
        (List.range' 1 K)).ret ∧
      vertexSetWeight w ((X \ I₀) ∩ I') ≤ β * vertexSetWeight w I' := by
  intro K b d
  set γ := β ^ 3 / (1000 * (t : ℝ))
  obtain ⟨hK25, hγ0, _, hKβ, _, _, h3dγ⟩ := branchParams_arith ht hβ0 hβ5
  have hwI'_nn : 0 ≤ vertexSetWeight w I' := Finset.sum_nonneg fun v _ ↦ hw v
  let G₁ := G.induce (V₁ : Set V)
  let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
  let layerF : Fin K → Finset V := fun i ↦ (layers[i.val + 1]'(by omega)).image Subtype.val
  have hlayer_disj : Pairwise fun i j : Fin K ↦ Disjoint (layerF i) (layerF j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨y, hy, hyx⟩
    have hxy : x = y := Subtype.ext hyx.symm
    subst hxy
    exact Set.disjoint_left.mp (disjoint_bfsLayer (show i.val + 1 ≠ j.val + 1 by
        intro h; exact hij (Fin.ext (by omega))))
      ((hbfs_spec (i.val + 1) (by omega) x).mp hx)
      ((hbfs_spec (j.val + 1) (by omega) x).mp hy)
  obtain ⟨ih', hih'_w⟩ := exists_pigeonhole_weight_le hw (by omega) layerF hlayer_disj I'
  set h'' := ih'.val + 1
  have hh''_lt : h'' < layers.length := by omega
  have hwX₂ : vertexSetWeight w (((layers.getD h'' ∅).image Subtype.val) ∩ I') ≤
      (β / 5) * vertexSetWeight w I' := by
    have hget : layers.getD h'' ∅ = layers[h'']'hh''_lt := by simp [hh''_lt]
    rw [hget]
    have hnn : 0 ≤ vertexSetWeight w (layerF ih' ∩ I') := Finset.sum_nonneg fun v _ ↦ hw v
    nlinarith
  obtain ⟨hH₁V₂, hV₂_eq, _, hH₂_len, hH₂_short, hattach₂, hH₂_set, hlayers₂, hcov_raw⟩ :=
    longHole_prefix_setup (G := G) hH₁_short hH₁_conn hattach₁ layers (h' := h'')
      (by omega) (by omega) (fun j hj z ↦ hbfs_spec j (by omega) z)
  have hcones := timedCones_spec (G := G₁) (Hset := H₁set) hH₁_conn layers (h' := h'')
    (by omega) (by omega) (fun j hj z ↦ hbfs_spec j (by omega) z)
  set V₂ : Finset ↥(V₁ : Set V) := (Finset.range h'').biUnion fun k ↦
    if hk : k < layers.length then layers[k]'hk else ∅
  let G₂ := G₁.induce (V₂ : Set ↥(V₁ : Set V))
  let H₂ : List ↥(V₂ : Set ↥(V₁ : Set V)) := H₁.attach.map fun ⟨z, hz⟩ ↦ ⟨z, hH₁V₂ z hz⟩
  have hH₂_len' : H₂.length = H₁.length := hH₂_len
  let cones := (timedCones G₁ H₁set layers h'').ret
  let D_fib : Fin H₁.length → Finset ↥(V₁ : Set V) := fun i ↦
    V₂.filter fun v ↦ H₁[i] ∈ cones v
  have hcov : ∀ v ∈ V₂, ∃ i : Fin H₁.length, v ∈ D_fib i := fun v hv ↦ by
    obtain ⟨i, hi⟩ := hcov_raw v hv
    exact ⟨i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
  have harc := timedFindMinHeavyArc_spec hm₁ D_fib V₂ hcov
  let a₁ := (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.1
  let L := (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.2
  let m := H₁.length
  have hm_gt : max (2 * t + 8) (6 * d) < m := hH₁_gt
  have hstrata_disj : ∀ (base : ℕ),
      Pairwise fun j₁ j₂ : Fin K ↦
        Disjoint ((arcFiberUnion hm₁ D_fib ((base + 2 * j₁.val * b) % m) b).image Subtype.val)
          ((arcFiberUnion hm₁ D_fib ((base + 2 * j₂.val * b) % m) b).image Subtype.val) := by
    intro base j₁ j₂ hne
    have hsep : 2 * b ≤ cyclicDist m ((base + 2 * j₁.val * b) % m)
        ((base + 2 * j₂.val * b) % m) := by
      rw [cyclicDist_mod]
      have hbound : ∀ u v : ℕ, u < v → v < K →
          2 * b ≤ cyclicDist m (base + 2 * u * b) (base + 2 * v * b) := by
        intro u v huv hvK
        have hle_d : 2 * (v - u) * b ≤ d := by
          calc 2 * (v - u) * b = 2 * b * (v - u) := by ring
            _ ≤ 2 * b * K := Nat.mul_le_mul_left _ (by omega)
        have hdiff_lt : 2 * (v - u) * b < m := by omega
        have hfwd : cyclicFwd m (base + 2 * u * b) (base + 2 * v * b) = 2 * (v - u) * b := by
          have hadd : base + 2 * v * b = base + 2 * u * b + 2 * (v - u) * b := by
            have hvu : u + (v - u) = v := by omega
            have : 2 * u * b + 2 * (v - u) * b = 2 * v * b := by
              calc 2 * u * b + 2 * (v - u) * b = 2 * (u + (v - u)) * b := by ring
                _ = 2 * v * b := by rw [hvu]
            omega
          rw [hadd, cyclicFwd_add_right hm₁ _ hdiff_lt]
        have hge1 : 2 * b ≤ 2 * (v - u) * b := by
          have : 1 ≤ v - u := by omega
          nlinarith
        have hne_mod : (base + 2 * u * b) % m ≠ (base + 2 * v * b) % m := by
          intro h
          have h0 : cyclicFwd m (base + 2 * u * b) (base + 2 * v * b) = 0 :=
            (cyclicFwd_eq_zero_iff hm₁ _ _).mpr h
          omega
        rw [cyclicDist_eq_min_sub hm₁ hne_mod, hfwd]; omega
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hbound j₁.val j₂.val hlt j₂.isLt
      · rw [cyclicDist_comm]; exact hbound j₂.val j₁.val hgt j₁.isLt
    have hcd := claim_disjoint_strata (G := G₂) ht hH₂_short (by omega) hattach₂
      (h' := h'' - 1) (b := b) (by omega) hlayers₂
      (a := (base + 2 * j₁.val * b) % m) (a' := (base + 2 * j₂.val * b) % m)
      (by simpa [hH₂_len] using hsep)
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨x, hx1, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨y, hy2, hyx⟩
    have hxy : x = y := Subtype.ext hyx.symm
    subst hxy
    simp only [mem_arcFiberUnion_iff, D_fib, Finset.mem_filter] at hx1 hy2
    obtain ⟨k₁, hk₁, hxV₂, hck₁⟩ := hx1
    obtain ⟨k₂, hk₂, _, hck₂⟩ := hy2
    have hrange : Set.range (fun i : Fin H₂.length ↦ H₂[i]) = {z | z ∈ H₂} := by
      ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem _, fun hz ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz; exact ⟨⟨i, hi⟩, rfl⟩⟩
    have hm1 : (⟨x, hxV₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈
        strataUnion G₂ (by omega) (fun i : Fin H₂.length ↦ H₂[i])
          ((base + 2 * j₁.val * b) % m) b := by
      rw [mem_strataUnion_iff, hrange, hH₂_set]
      exact ⟨k₁, hk₁, (hcones.2 ⟨x, hxV₂⟩
        (H₂[((base + 2 * j₁.val * b) % m + k₁) % H₂.length]'(Nat.mod_lt _ (by omega)))).mp
        (by simpa [H₂, hH₂_len] using hck₁)⟩
    have hm2 : (⟨x, hxV₂⟩ : ↥(V₂ : Set ↥(V₁ : Set V))) ∈
        strataUnion G₂ (by omega) (fun i : Fin H₂.length ↦ H₂[i])
          ((base + 2 * j₂.val * b) % m) b := by
      rw [mem_strataUnion_iff, hrange, hH₂_set]
      exact ⟨k₂, hk₂, (hcones.2 ⟨x, hxV₂⟩
        (H₂[((base + 2 * j₂.val * b) % m + k₂) % H₂.length]'(Nat.mod_lt _ (by omega)))).mp
        (by simpa [H₂, hH₂_len] using hck₂)⟩
    exact Set.disjoint_left.mp hcd hm1 hm2
  obtain ⟨j₃, hj₃_w⟩ := exists_pigeonhole_weight_le hw (by omega)
    (fun j : Fin K ↦
      (arcFiberUnion hm₁ D_fib ((a₁ + m - d + 2 * j.val * b) % m) b).image Subtype.val)
    (hstrata_disj (a₁ + m - d)) I'
  obtain ⟨j₄, hj₄_w⟩ := exists_pigeonhole_weight_le hw (by omega)
    (fun j : Fin K ↦ (arcFiberUnion hm₁ D_fib ((a₁ + L + 2 * j.val * b) % m) b).image Subtype.val)
    (hstrata_disj (a₁ + L)) I'
  set a := (a₁ + m - d + 2 * j₃.val * b) % m
  set a' := (a₁ + L + 2 * j₄.val * b) % m
  set X₂ : Finset V := (layers.getD h'' ∅).image Subtype.val
  set X₃ : Finset V := (arcFiberUnion hm₁ D_fib a b).image Subtype.val
  set X₄ : Finset V := (arcFiberUnion hm₁ D_fib a' b).image Subtype.val
  have hwX₃ : vertexSetWeight w (X₃ ∩ I') ≤ (β / 5) * vertexSetWeight w I' := by
    have hnn : 0 ≤ vertexSetWeight w (X₃ ∩ I') := Finset.sum_nonneg fun v _ ↦ hw v; nlinarith
  have hwX₄ : vertexSetWeight w (X₄ ∩ I') ≤ (β / 5) * vertexSetWeight w I' := by
    have hnn : 0 ≤ vertexSetWeight w (X₄ ∩ I') := Finset.sum_nonneg fun v _ ↦ hw v; nlinarith
  have hunion_le : ∀ A B : Finset V,
      vertexSetWeight w ((A ∪ B) ∩ I') ≤
        vertexSetWeight w (A ∩ I') + vertexSetWeight w (B ∩ I') := fun A B ↦ by
    rw [Finset.union_inter_distrib_right]; exact vertexSetWeight_union_le hw _ _
  have hsdiff_X₀ : ∀ Y : Finset V,
      vertexSetWeight w (((X₀ ∪ Y) \ I₀) ∩ I') ≤ vertexSetWeight w (Y ∩ I') := fun Y ↦ by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ ↦ hw v)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
    rcases hv with ⟨⟨hx0 | hy, hni⟩, hvI'⟩
    · exfalso
      have : v ∈ (X₀ \ I₀) ∩ I' :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx0, hni⟩, hvI'⟩
      rw [hX₀_disj] at this; simp at this
    · exact ⟨hy, hvI'⟩
  have hmem_h'' : h'' ∈ List.range' 1 K := List.mem_range'.mpr ⟨ih'.val, ih'.isLt, by omega⟩
  by_cases hLd : L ≤ d
  · set gap := cyclicFwd m a a'
    set Harc : Finset V :=
      (Finset.Ico b gap).image fun r ↦ (H₁[(a + r) % m]'(Nat.mod_lt _ hm₁)).1
    set X₅ : Finset V := closedNbhdFinset G Harc
    refine ⟨X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅, ?_, ?_⟩
    · rw [timedFlatMap_ret, List.mem_flatMap]
      refine ⟨h'', hmem_h'', (mem_branchForHeight_ret_iff (G := G) K b d I₀ X₀ X₁ V₁ H₁ hm₁ layers
        h'' _).mpr ?_⟩
      dsimp only
      rw [hV₂_eq]
      refine ⟨j₃.val, j₃.isLt, j₄.val, j₄.isLt, ?_⟩
      have hLd' : (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.2 ≤ d := hLd
      dsimp only [D_fib, cones, H₁set, G₁] at hLd'
      simp only [hLd', ↓reduceIte]
      rfl
    · have hgap_le : gap ≤ 3 * d := by
        have h2j3 : 2 * j₃.val * b + 2 * b ≤ d := by
          have h1' : j₃.val + 1 ≤ K := by omega
          calc 2 * j₃.val * b + 2 * b = 2 * b * (j₃.val + 1) := by ring
            _ ≤ 2 * b * K := Nat.mul_le_mul_left _ h1'
        have h2j4 : 2 * j₄.val * b + 2 * b ≤ d := by
          have h1' : j₄.val + 1 ≤ K := by omega
          calc 2 * j₄.val * b + 2 * b = 2 * b * (j₄.val + 1) := by ring
            _ ≤ 2 * b * K := Nat.mul_le_mul_left _ h1'
        have hlt : d - 2 * j₃.val * b + L + 2 * j₄.val * b < m := by omega
        have hadd_mod : (a + (d - 2 * j₃.val * b + L + 2 * j₄.val * b)) % m = a' % m := by
          calc (a + (d - 2 * j₃.val * b + L + 2 * j₄.val * b)) % m
              = (a₁ + m - d + 2 * j₃.val * b + (d - 2 * j₃.val * b + L + 2 * j₄.val * b)) % m := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = (m + (a₁ + L + 2 * j₄.val * b)) % m := by congr 1; omega
            _ = (a₁ + L + 2 * j₄.val * b) % m := Nat.add_mod_left _ _
            _ = a' % m := by rw [Nat.mod_mod]
        have h1 := cyclicFwd_add_right hm₁ a (r := d - 2 * j₃.val * b + L + 2 * j₄.val * b) hlt
        rw [← cyclicFwd_mod, hadd_mod, cyclicFwd_mod] at h1
        have : gap = d - 2 * j₃.val * b + L + 2 * j₄.val * b := h1
        omega
      have hHarc_card : (Harc.card : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by
        have h1 : Harc.card ≤ (Finset.Ico b gap).card := Finset.card_image_le
        rw [Nat.card_Ico] at h1
        exact_mod_cast (show Harc.card ≤ 3 * d by omega)
      have hHarc_light : ∀ u ∈ Harc, ¬ IsGammaHeavy G w γ I' u := by
        intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
        exact hlightV₁ _ (H₁[(a + r) % m]'(Nat.mod_lt _ hm₁)).2
      have hwX₅ : vertexSetWeight w (X₅ ∩ I') ≤ (β / 5) * vertexSetWeight w I' := by
        have hγW : 0 ≤ γ * vertexSetWeight w I' := mul_nonneg hγ0.le hwI'_nn
        calc vertexSetWeight w (X₅ ∩ I')
            ≤ (Harc.card : ℝ) * γ * vertexSetWeight w I' :=
              vertexSetWeight_inter_closedNbhd_le hw hHarc_light
          _ ≤ ((3 * d : ℕ) : ℝ) * γ * vertexSetWeight w I' := by
              rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hHarc_card hγW
          _ ≤ (β / 5) * vertexSetWeight w I' := mul_le_mul_of_nonneg_right h3dγ hwI'_nn
      have hassoc : X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅ = X₀ ∪ (X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅) := by
        simp [Finset.union_assoc]
      rw [hassoc]
      have h1 := hsdiff_X₀ (X₁ ∪ X₂ ∪ X₃ ∪ X₄ ∪ X₅)
      have h2 := hunion_le (X₁ ∪ X₂ ∪ X₃ ∪ X₄) X₅
      have h3 := hunion_le (X₁ ∪ X₂ ∪ X₃) X₄
      have h4 := hunion_le (X₁ ∪ X₂) X₃
      have h5 := hunion_le X₁ X₂
      linarith
  · refine ⟨X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄, ?_, ?_⟩
    · rw [timedFlatMap_ret, List.mem_flatMap]
      refine ⟨h'', hmem_h'', (mem_branchForHeight_ret_iff (G := G) K b d I₀ X₀ X₁ V₁ H₁ hm₁ layers
        h'' _).mpr ?_⟩
      dsimp only
      rw [hV₂_eq]
      refine ⟨j₃.val, j₃.isLt, j₄.val, j₄.isLt, ?_⟩
      have hLd' : ¬ (timedFindMinHeavyArc hm₁ D_fib V₂.card).ret.2 ≤ d := hLd
      dsimp only [D_fib, cones, H₁set, G₁] at hLd'
      simp only [hLd', ↓reduceIte]
      rfl
    · have hassoc : X₀ ∪ X₁ ∪ X₂ ∪ X₃ ∪ X₄ = X₀ ∪ (X₁ ∪ X₂ ∪ X₃ ∪ X₄) := by
        simp [Finset.union_assoc]
      rw [hassoc]
      have h1 := hsdiff_X₀ (X₁ ∪ X₂ ∪ X₃ ∪ X₄)
      have h2 := hunion_le (X₁ ∪ X₂ ∪ X₃) X₄
      have h3 := hunion_le (X₁ ∪ X₂) X₃
      have h4 := hunion_le X₁ X₂
      have hβW : 0 ≤ β * vertexSetWeight w I' := mul_nonneg hβ0.le hwI'_nn
      linarith

/-- For the correct choice `I₀ ⊆ I'` (with no `γ`-heavy vertex of `I'` in `V \ N[I₀]`),
`branchForI0` emits at least one pair `(X, I₀)` satisfying `w((X \ I₀) ∩ I') ≤ β * w(I')`. -/
private lemma branchForI0_exists_light [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {t : ℕ} (ht : 4 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ5 : β ≤ 1 / 5)
    {I' I₀ : Finset V} (hI' : G.IsIndepSet (I' : Set V)) (hsub : I₀ ⊆ I')
    (hlight : ∀ v : V, v ∉ closedNbhdFinset G I₀ →
      ¬ IsGammaHeavy G w (β ^ 3 / (1000 * (t : ℝ))) I' v) :
    ∃ X : Finset V, (X, I₀) ∈ (branchForI0 rep t (Nat.ceil (5 / β)) I₀).ret ∧
      vertexSetWeight w ((X \ I₀) ∩ I') ≤ β * vertexSetWeight w I' := by
  set γ := β ^ 3 / (1000 * (t : ℝ))
  set K := Nat.ceil (5 / β)
  set b := 4 * K + 1
  set d := 2 * b * K
  obtain ⟨hK25, hγ0, _, hKβ, htγ, hmaxγ, h3dγ⟩ := branchParams_arith ht hβ0 hβ5
  have hwI'_nn : 0 ≤ vertexSetWeight w I' := Finset.sum_nonneg fun v _ ↦ hw v
  let X₀ : Finset V := closedNbhdFinset G I₀
  let V₀ : Finset V := Finset.univ \ X₀
  let G₀ := G.induce (V₀ : Set V)
  let rep₀ := (rep.induceFinset V₀).ret
  have hX₀_disj : (X₀ \ I₀) ∩ I' = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨hvX₀, hvnot⟩ hvI'
    rcases mem_closedNbhdFinset_iff.mp hvX₀ with hv0 | ⟨u, huI₀, huv⟩
    · exact hvnot hv0
    · exact hI' (hsub huI₀) hvI' (fun heq ↦ hvnot (heq ▸ huI₀)) huv
  have hlightV₀ : ∀ u ∈ V₀, ¬ IsGammaHeavy G w γ I' u := fun u hu ↦
    hlight u (Finset.mem_sdiff.mp hu).2
  have hfh := lemma_find_hole rep₀ ht
  cases hopt : (findShortestLongHole rep₀ t).ret with
  | none =>
    obtain ⟨hret, _⟩ := branchForI0_of_none rep t K I₀ hopt
    rw [hret]
    have hgy := gyarfas_balanced_separator_spec rep₀ ht
    set Q₀ := (findGyarfasSeparator rep₀ t).ret
    let Q : Finset V := Q₀.image Subtype.val
    refine ⟨X₀ ∪ closedNbhdFinset G Q, List.mem_singleton.mpr rfl, ?_⟩
    have hsub_inter : ((X₀ ∪ closedNbhdFinset G Q) \ I₀) ∩ I' ⊆ closedNbhdFinset G Q ∩ I' := by
      intro v hv
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
      rcases hv with ⟨⟨hx0 | hq, hni⟩, hvI'⟩
      · exfalso
        have : v ∈ (X₀ \ I₀) ∩ I' :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx0, hni⟩, hvI'⟩
        rw [hX₀_disj] at this; simp at this
      · exact ⟨hq, hvI'⟩
    have hQ_light : ∀ u ∈ Q, ¬ IsGammaHeavy G w γ I' u := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨q, _, rfl⟩; exact hlightV₀ q.1 q.2
    have hQ_card : (Q.card : ℝ) ≤ (t : ℝ) := by
      have h1 : Q.card ≤ Q₀.card := Finset.card_image_le
      have h2 : Q₀.card ≤ t - 2 := hgy.2.1
      exact_mod_cast (show Q.card ≤ t by omega)
    have hγW : 0 ≤ γ * vertexSetWeight w I' := mul_nonneg hγ0.le hwI'_nn
    calc vertexSetWeight w (((X₀ ∪ closedNbhdFinset G Q) \ I₀) ∩ I')
        ≤ vertexSetWeight w (closedNbhdFinset G Q ∩ I') :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_inter fun v _ _ ↦ hw v
      _ ≤ (Q.card : ℝ) * γ * vertexSetWeight w I' :=
          vertexSetWeight_inter_closedNbhd_le hw hQ_light
      _ ≤ (t : ℝ) * γ * vertexSetWeight w I' := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hQ_card hγW
      _ ≤ (β / 5) * vertexSetWeight w I' := mul_le_mul_of_nonneg_right htγ hwI'_nn
      _ ≤ β * vertexSetWeight w I' := by nlinarith
  | some H₀ =>
    have hH₀_short : IsShortestLongHole G₀ t H₀ := by simpa [hopt] using hfh.2
    by_cases hshort : H₀.length ≤ max (2 * t + 8) (6 * d)
    · obtain ⟨hret, _⟩ := branchForI0_of_short rep t K I₀ hopt hshort
      rw [hret]
      let Hset : Finset V := (H₀.map Subtype.val).toFinset
      refine ⟨X₀ ∪ closedNbhdFinset G Hset, List.mem_singleton.mpr rfl, ?_⟩
      have hsub_inter :
          ((X₀ ∪ closedNbhdFinset G Hset) \ I₀) ∩ I' ⊆ closedNbhdFinset G Hset ∩ I' := by
        intro v hv
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hv ⊢
        rcases hv with ⟨⟨hx0 | hh, hni⟩, hvI'⟩
        · exfalso
          have : v ∈ (X₀ \ I₀) ∩ I' :=
            Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx0, hni⟩, hvI'⟩
          rw [hX₀_disj] at this; simp at this
        · exact ⟨hh, hvI'⟩
      have hH_light : ∀ u ∈ Hset, ¬ IsGammaHeavy G w γ I' u := by
        intro u hu
        rcases List.mem_map.mp (List.mem_toFinset.mp hu) with ⟨x, _, rfl⟩
        exact hlightV₀ x.1 x.2
      have hH_card : (Hset.card : ℝ) ≤ ((max (2 * t + 8) (6 * d) : ℕ) : ℝ) := by
        have h1 : Hset.card ≤ (H₀.map Subtype.val).length := List.toFinset_card_le _
        rw [List.length_map] at h1
        exact_mod_cast h1.trans hshort
      have hγW : 0 ≤ γ * vertexSetWeight w I' := mul_nonneg hγ0.le hwI'_nn
      calc vertexSetWeight w (((X₀ ∪ closedNbhdFinset G Hset) \ I₀) ∩ I')
          ≤ vertexSetWeight w (closedNbhdFinset G Hset ∩ I') :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_inter fun v _ _ ↦ hw v
        _ ≤ (Hset.card : ℝ) * γ * vertexSetWeight w I' :=
            vertexSetWeight_inter_closedNbhd_le hw hH_light
        _ ≤ ((max (2 * t + 8) (6 * d) : ℕ) : ℝ) * γ * vertexSetWeight w I' := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hH_card hγW
        _ ≤ β * vertexSetWeight w I' := mul_le_mul_of_nonneg_right hmaxγ hwI'_nn
    · have hm : 0 < H₀.length := by omega
      let P₀ : Finset ↥(V₀ : Set V) := (H₀.take (t - 1)).toFinset
      let H₀set : Finset ↥(V₀ : Set V) := H₀.toFinset
      let X₁₀ : Finset ↥(V₀ : Set V) :=
        Finset.univ.filter fun v ↦ v ∉ H₀set ∧ ∃ u ∈ P₀, G₀.Adj u v
      let X₁ : Finset V := X₁₀.image Subtype.val
      let V₁₀ := (timedReachable rep₀ (fun v ↦ decide (v ∉ X₁₀)) (H₀[0]'hm)).ret
      let V₁ : Finset V := V₁₀.image Subtype.val
      obtain ⟨hsubV₁, hV₁_sub_V₀, _, hH₁_short, hH₁_conn, hG₁_conn, hattach₁⟩ :=
        longHole_component_setup (G := G) rep₀ ht hH₀_short (by omega)
      obtain ⟨hret, _⟩ := branchForI0_of_long rep t K I₀ hopt hshort hm hsubV₁
      rw [hret]
      let H₁ : List ↥(V₁ : Set V) := H₀.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsubV₁ v hv⟩
      have hH₁_len : H₁.length = H₀.length := by simp [H₁]
      have hm₁ : 0 < H₁.length := by omega
      let G₁ := G.induce (V₁ : Set V)
      let H₁set : Finset ↥(V₁ : Set V) := H₁.toFinset
      have hH₁ne : (H₁set : Set ↥(V₁ : Set V)).Nonempty := by
        obtain ⟨⟨z, hz⟩⟩ := hH₁_conn.nonempty; exact ⟨z, hz⟩
      have hbfs := timedBFSLayers_spec hG₁_conn hH₁ne K
      obtain ⟨_, hbfs_len, hbfs_spec⟩ := hbfs
      set layers := (timedBFSLayers G₁ H₁set K).ret
      have hwX₁ : vertexSetWeight w (X₁ ∩ I') ≤ (β / 5) * vertexSetWeight w I' := by
        let P_V : Finset V := P₀.image Subtype.val
        have hsub1 : X₁ ∩ I' ⊆ closedNbhdFinset G P_V ∩ I' := by
          intro v hv
          simp only [Finset.mem_inter, X₁, Finset.mem_image] at hv
          obtain ⟨⟨u, hu10, rfl⟩, huI'⟩ := hv
          obtain ⟨_, p₀, hp₀, hadj⟩ := (Finset.mem_filter.mp hu10).2
          exact Finset.mem_inter.mpr ⟨mem_closedNbhdFinset_iff.mpr
            (Or.inr ⟨p₀.1, Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩, hadj⟩), huI'⟩
        have hP_light : ∀ u ∈ P_V, ¬ IsGammaHeavy G w γ I' u := by
          intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact hlightV₀ x.1 x.2
        have hP_card : (P_V.card : ℝ) ≤ (t : ℝ) := by
          have h1 : P_V.card ≤ P₀.card := Finset.card_image_le
          have h2 : P₀.card ≤ (H₀.take (t - 1)).length := List.toFinset_card_le _
          rw [List.length_take] at h2
          exact_mod_cast (show P_V.card ≤ t by omega)
        have hγW : 0 ≤ γ * vertexSetWeight w I' := mul_nonneg hγ0.le hwI'_nn
        calc vertexSetWeight w (X₁ ∩ I')
            ≤ vertexSetWeight w (closedNbhdFinset G P_V ∩ I') :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun v _ _ ↦ hw v
          _ ≤ (P_V.card : ℝ) * γ * vertexSetWeight w I' :=
              vertexSetWeight_inter_closedNbhd_le hw hP_light
          _ ≤ (t : ℝ) * γ * vertexSetWeight w I' := by
              rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hP_card hγW
          _ ≤ (β / 5) * vertexSetWeight w I' := mul_le_mul_of_nonneg_right htγ hwI'_nn
      exact branchForHeight_exists_light hw ht hβ0 hβ5 I' I₀ X₀ X₁ V₁ H₁ hm₁ layers
        hX₀_disj hwX₁ (fun v hv ↦ hlightV₀ v (hV₁_sub_V₀ v hv)) hH₁_short
        (by simpa [K, b, d, H₁] using Nat.lt_of_not_ge hshort)
        hH₁_conn hattach₁ hbfs_len hbfs_spec

/-- Nonemptiness of `timedFlatMap (branchForHeight ...) (List.range' 1 K_strata)` with abstract
`V₁, H₁, layers` parameters. -/
private lemma branchForHeight_flatMap_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {K_strata : ℕ} (hK : 1 ≤ K_strata) (b d : ℕ)
    (I₀ X₀ X₁ V₁ : Finset V) (H₁ : List ↥(V₁ : Set V)) (hm₁ : 0 < H₁.length) (hH₁_nd : H₁.Nodup)
    (hH₁_conn : ((G.induce (V₁ : Set V)).induce (H₁.toFinset : Set ↥(V₁ : Set V))).Connected)
    (hG₁_conn : (G.induce (V₁ : Set V)).Connected) :
    (timedFlatMap
      (branchForHeight (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁
        (timedBFSLayers (G.induce (V₁ : Set V)) H₁.toFinset K_strata).ret)
      (List.range' 1 K_strata)).ret ≠ [] := by
  have hH₁ne : (H₁.toFinset : Set ↥(V₁ : Set V)).Nonempty := by
    obtain ⟨⟨z, hz⟩⟩ := hH₁_conn.nonempty; exact ⟨z, hz⟩
  obtain ⟨_, hbfs_len, hbfs_spec⟩ := timedBFSLayers_spec hG₁_conn hH₁ne K_strata
  intro hnil
  rw [timedFlatMap_ret, List.flatMap_eq_nil_iff] at hnil
  have h1mem : 1 ∈ List.range' 1 K_strata := List.mem_range'.mpr ⟨0, by omega, by omega⟩
  have h1nil := hnil 1 h1mem
  have hlen := (branchForHeight_bounds (G := G) K_strata b d I₀ X₀ X₁ V₁ H₁ hm₁ hH₁_nd
    (timedBFSLayers (G.induce (V₁ : Set V)) H₁.toFinset K_strata).ret
    (by omega) (by omega) hH₁_conn (fun j hj z ↦ hbfs_spec j (by omega) z) (h' := 1)
    (by omega)).1
  rw [h1nil, List.length_nil] at hlen
  have : 1 ≤ K_strata * K_strata := Nat.mul_pos (by omega) (by omega)
  omega

private lemma branchForI0_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) {t K_strata : ℕ} (ht : 4 ≤ t) (hK : 1 ≤ K_strata)
    (I₀ : Finset V) :
    ∃ X : Finset V, (X, I₀) ∈ (branchForI0 rep t K_strata I₀).ret := by
  have hne : (branchForI0 rep t K_strata I₀).ret ≠ [] := by
    let b := 4 * K_strata + 1
    let d := 2 * b * K_strata
    let X₀ := closedNbhdFinset G I₀
    let V₀ := Finset.univ \ X₀
    let G₀ := G.induce (V₀ : Set V)
    let rep₀ := (rep.induceFinset V₀).ret
    have hfh := lemma_find_hole rep₀ ht
    cases hopt : (findShortestLongHole rep₀ t).ret with
    | none =>
      obtain ⟨hret, _⟩ := branchForI0_of_none rep t K_strata I₀ hopt
      rw [hret]; simp
    | some H₀ =>
      have hH₀_short : IsShortestLongHole G₀ t H₀ := by simpa [hopt] using hfh.2
      by_cases hshort : H₀.length ≤ max (2 * t + 8) (6 * d)
      · obtain ⟨hret, _⟩ := branchForI0_of_short rep t K_strata I₀ hopt hshort
        rw [hret]; simp
      · have hm : 0 < H₀.length := by omega
        obtain ⟨hsub, _, hH₁_nd, _, hH₁_conn, hG₁_conn, _⟩ :=
          longHole_component_setup (G := G) rep₀ ht hH₀_short (by omega)
        obtain ⟨hret, _⟩ := branchForI0_of_long rep t K_strata I₀ hopt hshort hm hsub
        rw [hret]
        exact branchForHeight_flatMap_nonempty hK b d I₀ X₀ _ _ _ _ hH₁_nd hH₁_conn hG₁_conn
  obtain ⟨⟨X, J⟩, hp⟩ := List.exists_mem_of_ne_nil _ hne
  have hp2 : J = I₀ := ((branchForI0_sound rep ht hK I₀).2.2 (X, J) hp).1
  subst hp2
  exact ⟨X, hp⟩

/-- **Claim 1 (`clm:set_X`, `main.tex:451-472`)**: Given a vertex-weighted graph `(G, w)` with
`rep : AdjListRep G`, `t ≥ 4`, and `0 < β ≤ 1 / 5`, setting `γ = β^3 / (1000 * t)`,
`K_heavy = heavyCoverBound |V(G)| γ`, and `K_strata = ⌈5 / β⌉`, `buildBranchingFamily` enumerates
a family `𝒳` of pairs `(X, J)` satisfying Properties 1–4 of `clm:set_X`. -/
theorem claim_set_X [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {t : ℕ} (ht : 4 ≤ t) {β : ℝ} (hβ0 : 0 < β) (hβ5 : β ≤ 1 / 5) :
    let γ := β ^ 3 / (1000 * (t : ℝ))
    let K_heavy := heavyCoverBound (Fintype.card V) γ
    let K_strata := Nat.ceil (5 / β)
    let res := buildBranchingFamily rep t K_heavy K_strata
    res.ret.length ≤ (Fintype.card V + 1) ^ K_heavy * (K_strata ^ 3 + 1) ∧
    res.time ≤
      10 * (K_heavy + 1) ^ 2 * (Fintype.card V + 1) ^ (K_heavy + 1) +
      (Fintype.card V + 1) ^ K_heavy *
        ((4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
          (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (Fintype.card V + 3) ^ 4 +
          (K_strata ^ 3 + 2)) + 2 ∧
    (∀ p ∈ res.ret,
      G.IsIndepSet (p.2 : Set V) ∧
      closedNbhdFinset G p.2 ⊆ p.1 ∧
      ∀ D : Finset V, D.Nonempty → (∀ v ∈ D, v ∉ p.1) → (G.induce (D : Set V)).Connected →
        (∀ u ∈ D, ∀ v : V, v ∉ p.1 → G.Adj u v → v ∈ D) →
        (∃ H : List V, IsHoleList G t H ∧ ∀ u ∈ H, ∀ v ∈ D, v ≠ u ∧ ¬ G.Adj u v) ∨
        6 * D.card ≤ 5 * Fintype.card V) ∧
    (∀ I' : Finset V, G.IsIndepSet (I' : Set V) →
      ∃ p ∈ res.ret, p.2 ⊆ I' ∧
        vertexSetWeight w ((p.1 \ p.2) ∩ I') ≤ β * vertexSetWeight w I') := by
  intro γ K_heavy K_strata
  obtain ⟨hK25, hγ0, hγ1, _, _, _, _⟩ := branchParams_arith ht hβ0 hβ5
  have hdh := lemma_delete_heavy rep hw hγ0 hγ1
  obtain ⟨hdh_len, hdh_t, hdh_indep, hdh_cov⟩ := hdh
  set famI0 := (enumerateHeavyCover rep K_heavy).ret
  have hK1 : 1 ≤ K_strata := by dsimp only [K_strata]; omega
  have hsound := fun I₀ (_ : I₀ ∈ famI0) ↦ branchForI0_sound rep ht hK1 I₀
  have hfm_t := timedFlatMap_time_le (branchForI0 rep t K_strata) famI0
    (B := (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
      (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4)
    (L := K_strata ^ 3 + 1)
    (fun I₀ hI₀ ↦ (hsound I₀ hI₀).2.1)
    (fun I₀ hI₀ ↦ (hsound I₀ hI₀).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [buildBranchingFamily_ret, List.length_flatMap]
    have hsum := List.sum_le_length_nsmul _ (K_strata ^ 3 + 1) fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨I₀, hI₀, rfl⟩
      exact (hsound I₀ hI₀).1
    simp only [List.length_map, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ hdh_len)
  · rw [buildBranchingFamily_time]
    have hdh_t' : (enumerateHeavyCover rep K_heavy).time ≤
        10 * (K_heavy + 1) ^ 2 * (Fintype.card V + 1) ^ (K_heavy + 1) := hdh_t
    have hdh_len' : famI0.length ≤ (Fintype.card V + 1) ^ K_heavy := hdh_len
    have hmul := Nat.mul_le_mul_right
      (((4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
        (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4) +
        (K_strata ^ 3 + 1) + 1) hdh_len'
    have hge1 : 1 ≤ (Fintype.card V + 3) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    have hle_inner :
        ((4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
          (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4) +
          (K_strata ^ 3 + 1) + 1 ≤
        (4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
          (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (Fintype.card V + 3) ^ 4 +
          (K_strata ^ 3 + 2) := by nlinarith
    have hmul2 := Nat.mul_le_mul_left ((Fintype.card V + 1) ^ K_heavy) hle_inner
    have hfm_t' :
        (timedFlatMap (branchForI0 rep t K_strata) (enumerateHeavyCover rep K_heavy).ret).time ≤
        famI0.length * (((4 * t ^ 2 + 16 * t + 40) * (Fintype.card V + 3) ^ (t + 3) +
          (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 20) * (Fintype.card V + 3) ^ 4) +
          (K_strata ^ 3 + 1) + 1) + 1 := hfm_t
    omega
  · intro p hp
    simp only [buildBranchingFamily_ret, List.mem_flatMap] at hp
    obtain ⟨I₀, hI₀, hpI₀⟩ := hp
    obtain ⟨hp2, hnbhd, hcomp⟩ := (hsound I₀ hI₀).2.2 p hpI₀
    exact ⟨hp2 ▸ (hdh_indep I₀ hI₀).1, hnbhd, hcomp⟩
  · intro I' hI'
    have hwI'_nn : 0 ≤ vertexSetWeight w I' := Finset.sum_nonneg fun v _ ↦ hw v
    by_cases hpos : 0 < vertexSetWeight w I'
    · obtain ⟨I₀, hI₀_mem, hI₀_sub, hI₀_cov⟩ := hdh_cov I' hI' hpos
      have hlight : ∀ v : V, v ∉ closedNbhdFinset G I₀ → ¬ IsGammaHeavy G w γ I' v := by
        intro v hv hhv
        obtain ⟨u, huI₀, rfl | huv⟩ := hI₀_cov v hhv
        · exact hv (mem_closedNbhdFinset_iff.mpr (Or.inl huI₀))
        · exact hv (mem_closedNbhdFinset_iff.mpr (Or.inr ⟨u, huI₀, huv⟩))
      obtain ⟨X, hX_mem, hX_w⟩ :=
        branchForI0_exists_light rep hw ht hβ0 hβ5 hI' hI₀_sub hlight
      refine ⟨(X, I₀), ?_, hI₀_sub, hX_w⟩
      simp only [buildBranchingFamily_ret, List.mem_flatMap]
      exact ⟨I₀, hI₀_mem, hX_mem⟩
    · have hw0 : vertexSetWeight w I' = 0 := le_antisymm (not_lt.mp hpos) hwI'_nn
      have hempty_mem : (∅ : Finset V) ∈ famI0 := empty_mem_enumerateHeavyCover rep K_heavy
      obtain ⟨X, hX_mem⟩ := branchForI0_nonempty rep ht hK1 ∅
      refine ⟨(X, ∅), ?_, Finset.empty_subset I', ?_⟩
      · simp only [buildBranchingFamily_ret, List.mem_flatMap]
        exact ⟨∅, hempty_mem, hX_mem⟩
      · have hle : vertexSetWeight w ((X \ ∅) ∩ I') ≤ vertexSetWeight w I' :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ ↦ hw v
        rw [hw0] at hle
        rw [hw0, mul_zero]
        exact hle

end BranchingFamily

end Papers.arxiv_2602_18317

end
