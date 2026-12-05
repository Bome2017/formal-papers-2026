module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah Gold, "Adversarial Configurations for
   the ReCom Transition Function", arXiv:2606.01333, https://arxiv.org/abs/2606.01333. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_01333/README.md.
-/

public import Papers.arxiv_2606_01333.AdversarialGrid

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Highway Embedding and Proof of Theorem 8 (`thm:main`)

Building on the rotationally symmetric 3-partition `advPartition n` of `advGrid n` constructed in
`AdversarialGrid.lean`, this module:

- constructs the explicit `HighwayGraph` (`def:highway`) on `G_n[R₁ⁿ ∪ R₂ⁿ]` (`advMerge12Highway`);
- uses 180-degree point-reflection symmetry to identify `G_n[R₂ⁿ ∪ R₃ⁿ] ≃g G_n[R₁ⁿ ∪ R₂ⁿ]`
  (`advMerge23IsoMerge12`);
- proves the exponential escape-probability and expected-waiting-time bounds
  (`advPartition_escapeProb_le`, `advPartition_expectedSteps_ge_exp`);
- proves **Theorem 8 (`thm:main`)** (`exists_adversarial_recom_family`); and
- provides an unconditional intended-domain non-vacuity witness at `n = 1`
  (`witness_n1_highway_and_partition`).
-/

public section

open Finset

namespace Papers.arxiv_2606_01333

section HighwayEmbedding

/-- Explicit **HighwayGraph** structure (`def:highway`) on the induced subgraph `G_n[R₁ⁿ ∪ R₂ⁿ]`
with ladder half-length `advM n` and any balance tolerance `ε ∈ [0, 1 / 12)`. -/
def advMerge12Highway (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε12 : ε < 1 / 12) :
    HighwayGraph ((advR1 n ∪ advR2 n : Finset _) : Set (Fin (advS n) × Fin (advS n)))
      (advM n) ε := by
  set V := ((advR1 n ∪ advR2 n : Finset _) : Set (Fin (advS n) × Fin (advS n)))
  set G := (advGrid n).induce V
  have hS := advS_eq n
  have hL := advL_eq n
  have hA := advA_eq n
  have hM := advM_eq n
  have hQpos := advQ_pos n
  have hQ5 := advQ_add_five_le_advS n
  have hWT := advWidthT_eq n
  -- Five pieces as `Finset V` / embeddings
  let RL : Finset V := Finset.univ.filter fun p => p.1.1.val < advA n
  let RR : Finset V := Finset.univ.filter fun p =>
    advA n + advL n ≤ p.1.1.val ∧ p.1.1.val ≤ advA n + 2 * advL n + 1 ∧ p.1.2.val ≤ advS n - 2
  let RT : Finset V := Finset.univ.filter fun p => inRT n p.1.1.val p.1.2.val
  let lad : Fin 2 × Fin (2 * advM n + 1) ↪ V :=
    ⟨fun ⟨r, j⟩ =>
      ⟨(⟨advA n + j.val, by omega⟩,
        ⟨if r = 0 then 1 else 0, by split_ifs <;> omega⟩),
       Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr
         (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; split_ifs <;> omega⟩)))⟩,
     fun ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h => by
       have h1 := congr_arg (fun x : V => x.1.1.val) h
       have h2 := congr_arg (fun x : V => x.1.2.val) h
       dsimp at h1 h2
       have hj : j₁ = j₂ := Fin.ext (by omega)
       have hr : r₁ = r₂ := by fin_cases r₁ <;> fin_cases r₂ <;> simp at h2 ⊢
       exact Prod.ext hr hj⟩
  have hlad1 : ∀ (r : Fin 2) (j : Fin (2 * advM n + 1)),
      (lad (r, j)).1.1.val = advA n + j.val := fun _ _ => rfl
  have hlad2 : ∀ (r : Fin 2) (j : Fin (2 * advM n + 1)),
      (lad (r, j)).1.2.val = if r = 0 then 1 else 0 := fun _ _ => rfl
  let vT : V :=
    ⟨(⟨advA n + advM n, by omega⟩, ⟨2, by omega⟩),
     Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr
       (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  let attL : Fin 2 → V := fun r =>
    ⟨(⟨advA n - 1, by omega⟩, ⟨if r = 0 then 1 else 0, by split_ifs <;> omega⟩),
     Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr (Or.inl (by dsimp; omega)))⟩
  let attR : Fin 2 → V := fun r =>
    ⟨(⟨advA n + advL n, by omega⟩, ⟨if r = 0 then 1 else 0, by split_ifs <;> omega⟩),
     Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr
       (Or.inr (Or.inr (Or.inr (Or.inr
         ⟨le_rfl, by dsimp; omega, by dsimp; split_ifs <;> omega⟩)))))⟩
  let attT : V :=
    ⟨(⟨advA n + advM n, by omega⟩, ⟨3, by omega⟩),
     Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr
       (Or.inr (Or.inr (Or.inr (Or.inl ((inRT_iff n (advA n + advM n) 3).mpr
         ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩))))))⟩
  -- Helper: connectedness of a solid rectangle inside `G`
  have hrect_conn : ∀ (x₀ x₁ y₀ y₁ : ℕ) (hx : x₀ ≤ x₁) (hx1 : x₁ < advS n)
      (hy : y₀ ≤ y₁) (hy1 : y₁ < advS n)
      (S : Finset V) (hS_iff : ∀ p : V, p ∈ S ↔ x₀ ≤ p.1.1.val ∧ p.1.1.val ≤ x₁ ∧
        y₀ ≤ p.1.2.val ∧ p.1.2.val ≤ y₁)
      (hmemV : ∀ (x y : ℕ) (_hx0 : x₀ ≤ x) (_hx1 : x ≤ x₁) (_hy0 : y₀ ≤ y) (_hy1 : y ≤ y₁),
        (⟨x, by omega⟩, ⟨y, by omega⟩) ∈ (advR1 n ∪ advR2 n)),
      (G.induce (S : Set V)).Connected := by
    intro x₀ x₁ y₀ y₁ hx hx1 hy hy1 S hS_iff hmemV
    let base : V := ⟨(⟨x₀, by omega⟩, ⟨y₀, by omega⟩),
      Finset.mem_coe.mpr (hmemV x₀ y₀ le_rfl hx le_rfl hy)⟩
    have hbase : base ∈ (S : Set V) :=
      Finset.mem_coe.mpr ((hS_iff base).mpr ⟨le_rfl, hx, le_rfl, hy⟩)
    have : Nonempty (S : Set V) := ⟨⟨base, hbase⟩⟩
    have hreach : ∀ p : (S : Set V), (G.induce (S : Set V)).Reachable ⟨base, hbase⟩ p := by
      intro ⟨p, hp⟩
      have hp' := (hS_iff p).mp (Finset.mem_coe.mp hp)
      let Sgrid : Set (Fin (advS n) × Fin (advS n)) :=
        {q | x₀ ≤ q.1.val ∧ q.1.val ≤ x₁ ∧ y₀ ≤ q.2.val ∧ q.2.val ≤ y₁}
      let lift : (advGrid n).induce Sgrid →g G.induce (S : Set V) :=
        { toFun := fun q =>
            let qV : V := ⟨q.1, Finset.mem_coe.mpr
              (hmemV q.1.1.val q.1.2.val q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)⟩
            ⟨qV, Finset.mem_coe.mpr ((hS_iff qV).mpr q.2)⟩
          map_rel' := fun h => h }
      have h1 := squareGridGraph_induce_reachable_horiz (S := Sgrid) (y := ⟨y₀, by omega⟩)
        (x₁ := x₀) (x₂ := p.1.1.val) hp'.1 p.1.1.isLt
        (fun x h1 h2 => ⟨h1, by dsimp; omega, le_rfl, hy⟩)
      have h2 := squareGridGraph_induce_reachable_vert (S := Sgrid) (x := p.1.1)
        (y₁ := y₀) (y₂ := p.1.2.val) hp'.2.2.1 p.1.2.isLt
        (fun y h1 h2 => ⟨hp'.1, hp'.2.1, h1, by dsimp; omega⟩)
      exact (h1.trans h2).map lift
    exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)
  -- Connectedness of `RT`
  have hRT_conn : (G.induce (RT : Set V)).Connected := by
    have hattT_mem : attT ∈ (RT : Set V) := by
      simp only [Finset.mem_coe, RT, Finset.mem_filter, Finset.mem_univ, true_and, attT]
      rw [inRT_iff]
      exact ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩
    have : Nonempty (RT : Set V) := ⟨⟨attT, hattT_mem⟩⟩
    let Sgrid : Set (Fin (advS n) × Fin (advS n)) := {q | inRT n q.1.val q.2.val}
    let lift : (advGrid n).induce Sgrid →g G.induce (RT : Set V) :=
      { toFun := fun q =>
          let qV : V := ⟨q.1, Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n q.1).mpr
            (Or.inr (Or.inr (Or.inr (Or.inl q.2)))))⟩
          ⟨qV, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)⟩
        map_rel' := fun h => h }
    have hreach : ∀ p : (RT : Set V), (G.induce (RT : Set V)).Reachable p ⟨attT, hattT_mem⟩ := by
      intro ⟨p, hp⟩
      have hrt : inRT n p.1.1.val p.1.2.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hrt' := (inRT_iff n p.1.1.val p.1.2.val).mp hrt
      have hrt1 : advA n + 1 ≤ p.1.1.val := hrt'.1
      have hrt2 : p.1.1.val ≤ advA n + advL n - 2 := hrt'.2.1
      have hy3 : 3 ≤ p.1.2.val := by rcases hrt'.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hup := (squareGridGraph_induce_reachable_vert (S := Sgrid) (x := p.1.1)
        (y₁ := 3) (y₂ := p.1.2.val) hy3 p.1.2.isLt (fun y h1 h2 => by
          by_cases hEq : y = p.1.2.val
          · subst hEq; exact hrt
          · exact (inRT_iff n p.1.1.val y).mpr
              ⟨hrt1, hrt2, Or.inl ⟨h1, by rcases hrt'.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩⟩)
        ).symm
      have hrow : ((advGrid n).induce Sgrid).Reachable
          ⟨(p.1.1, ⟨3, by omega⟩),
            (inRT_iff n p.1.1.val 3).mpr ⟨hrt1, hrt2, Or.inl ⟨le_rfl, by omega⟩⟩⟩
          ⟨attT.1,
            (inRT_iff n (advA n + advM n) 3).mpr
              ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩⟩ := by
        by_cases hle : p.1.1.val ≤ advA n + advM n
        · exact squareGridGraph_induce_reachable_horiz hle (by omega)
            (fun x h1 h2 =>
              (inRT_iff n x 3).mpr ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩)
        · exact (squareGridGraph_induce_reachable_horiz (x₁ := advA n + advM n) (x₂ := p.1.1.val)
            (by omega) p.1.1.isLt
            (fun x h1 h2 =>
              (inRT_iff n x 3).mpr ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩)).symm
      exact (hup.trans hrow).map lift
    exact SimpleGraph.Connected.mk fun u v => (hreach u).trans (hreach v).symm
  -- Cardinality calculations for the size bounds of `RL`, `RR`, `RT`
  have hcardV : Fintype.card V = 2 * (advS n * advS n / 3) := by
    have hd12 : Disjoint (advR1 n) (advR2 n) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have c1 := (mem_advR1_iff n p).mp h1; have c2 := (mem_advR2_iff n p).mp h2
      rw [c1] at c2; exact absurd c2 (by decide)
    have hcoe : Fintype.card V = (advR1 n ∪ advR2 n).card := by simp [V]
    rw [hcoe, Finset.card_union_of_disjoint hd12, advR1_card, advR2_card]; omega
  have hcardV_eq : Fintype.card V = 6 * (48 * (n + 1) + 1) ^ 2 := by
    rw [hcardV]
    have hS3 : advS n = 3 * (48 * (n + 1) + 1) := by rw [advS_eq]; omega
    rw [hS3]
    have hmul : 3 * (48 * (n + 1) + 1) * (3 * (48 * (n + 1) + 1)) =
        3 * (3 * (48 * (n + 1) + 1) ^ 2) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide)]
    ring
  have hcardRL : RL.card = advA n * advS n := by
    have hbij : RL.card = (Finset.Ico 0 (advA n) ×ˢ Finset.Ico 0 (advS n)).card := by
      refine Finset.card_bij (fun p _ => (p.1.1.val, p.1.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [RL, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨Nat.zero_le _, hp⟩, ⟨Nat.zero_le _, p.1.2.isLt⟩⟩
      · intro p₁ _ p₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Subtype.ext (Prod.ext (Fin.ext hEq.1) (Fin.ext hEq.2))
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_Ico] at hq
        let p : V := ⟨(⟨q.1, by omega⟩, ⟨q.2, hq.2.2⟩),
          Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr (Or.inl hq.1.2))⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.2⟩, rfl⟩
    rw [hbij, Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.sub_zero]
  have hcardRR : RR.card = (advL n + 2) * (advS n - 1) := by
    have hbij : RR.card = (Finset.Ico 0 (advL n + 2) ×ˢ Finset.Ico 0 (advS n - 1)).card := by
      refine Finset.card_bij (fun p _ => (p.1.1.val - (advA n + advL n), p.1.2.val)) ?_ ?_ ?_
      · intro p hp
        simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_Ico]; omega
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq] at hEq
        exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext hEq.2))
      · intro q hq
        simp only [Finset.mem_product, Finset.mem_Ico] at hq
        let p : V := ⟨(⟨advA n + advL n + q.1, by omega⟩, ⟨q.2, by omega⟩),
          Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))))⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [p]; omega,
          by dsimp [p]; omega, by dsimp [p]; omega⟩, by dsimp [p]; exact Prod.ext (by omega) rfl⟩
    rw [hbij, Finset.card_product, Nat.card_Ico, Nat.card_Ico, Nat.sub_zero, Nat.sub_zero]
  have hcardRT : RT.card = advMassT n := by
    rw [← card_inRT n]
    refine Finset.card_bij (fun p _ => p.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro p hp
      simp only [RT, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let pV : V := ⟨p, Finset.mem_coe.mpr ((mem_advR1_union_advR2_iff n p).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl hp)))))⟩
      exact ⟨pV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  -- Build the `HighwayGraph`!
  refine {
    graph := G
    m_pos := advM_pos n
    eps_nonneg := hε0
    eps_lt := hε12
    regionL := RL
    regionR := RR
    regionT := RT
    ladder := lad
    tendril := vT
    attachL := attL
    attachR := attR
    attachT := attT
    regionL_connected := hrect_conn 0 (advA n - 1) 0 (advS n - 1) (by omega) (by omega)
      (by omega) (by omega) RL
      (fun p => by simp only [RL, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun x y _ hx2 _ _ => (mem_advR1_union_advR2_iff n _).mpr (Or.inl (by dsimp; omega)))
    regionR_connected := hrect_conn (advA n + advL n) (advA n + 2 * advL n + 1) 0 (advS n - 2)
      (by omega) (by omega) (by omega) (by omega) RR
      (fun p => by simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun x y hx1 hx2 _ hy2 => (mem_advR1_union_advR2_iff n _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx1, hx2, hy2⟩)))))
    regionT_connected := hRT_conn
    attachL_mem := fun r => by simp [RL, attL]; omega
    attachR_mem := fun r => by
      simp only [RR, attR, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    attachT_mem := by
      simp only [RT, attT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [inRT_iff]
      exact ⟨by omega, by omega, Or.inl ⟨le_rfl, by omega⟩⟩
    disjoint_LR := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [RL, RR, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    disjoint_LT := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [RL, RT, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [inRT_iff] at h2; omega
    disjoint_RT := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [RR, RT, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [inRT_iff] at h2; omega
    ladder_notMem_L := fun ⟨r, j⟩ => by
      simp only [RL, Finset.mem_filter, Finset.mem_univ, true_and, hlad1]; omega
    ladder_notMem_R := fun ⟨r, j⟩ => by
      simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and, hlad1]; omega
    ladder_notMem_T := fun ⟨r, j⟩ => by
      simp only [RT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [inRT_iff, hlad1, hlad2]
      rintro ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> split_ifs at * <;> omega
    tendril_notMem_L := by
      simp only [RL, vT, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    tendril_notMem_R := by
      simp only [RR, vT, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    tendril_notMem_T := by
      simp only [RT, vT, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [inRT_iff]
      rintro ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
    ladder_ne_tendril := fun ⟨r, j⟩ h => by
      have h2 := congr_arg (fun x : V => x.1.2.val) h
      rw [hlad2] at h2; dsimp [vT] at h2; split_ifs at h2; omega
    cover := fun p => by
      have hmem := (mem_advR1_union_advR2_iff n p.1).mp (Finset.mem_coe.mp p.2)
      rcases hmem with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | h4 | h5
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · right; right; right; left
        refine ⟨(if p.1.2.val = 1 then 0 else 1, ⟨p.1.1.val - advA n, by omega⟩), ?_⟩
        apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
        · rw [hlad1]; dsimp; omega
        · rw [hlad2]; split_ifs <;> omega
      · right; right; right; right
        exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)))
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩))
    ladder_adj_iff := by
      intro ⟨r, j⟩ w
      have hw := (mem_advR1_union_advR2_iff n w.1).mp (Finset.mem_coe.mp w.2)
      have hjLt : j.val < 2 * advM n + 1 := j.isLt
      change (squareGridGraph (advS n) (advS n)).Adj (lad (r, j)).1 w.1 ↔ _
      rw [squareGridGraph_adj_iff]
      constructor
      · intro hadj
        rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
        · have hx' : w.1.1.val = advA n + j.val := by
            have := (congr_arg Fin.val hx).symm; rw [hlad1] at this; exact this
          rw [hlad2] at hy
          fin_cases r
          · have hwy : w.1.2.val = 2 := by dsimp at hy; omega
            rcases hw with h | ⟨_, _, _⟩ | ⟨hxM, _⟩ | hrt | ⟨_, _, _⟩
            · omega
            · omega
            · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp; omega, ?_⟩)))
              exact Subtype.ext (Prod.ext (Fin.ext hxM) (Fin.ext hwy))
            · rw [inRT_iff] at hrt; rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            · omega
          · refine Or.inl ⟨0, by dsimp; decide, ?_⟩
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
            · rw [hlad1]; exact hx'
            · rw [hlad2]; dsimp at hy ⊢; omega
        · have hx' : w.1.1.val = advA n + j.val := by
            have := (congr_arg Fin.val hx).symm; rw [hlad1] at this; exact this
          rw [hlad2] at hy
          fin_cases r
          · refine Or.inl ⟨1, by dsimp; decide, ?_⟩
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
            · rw [hlad1]; exact hx'
            · rw [hlad2]; dsimp at hy ⊢; omega
          · dsimp at hy; omega
        · have hy' : w.1.2.val = if r = 0 then 1 else 0 := by
            have := (congr_arg Fin.val hy).symm; rw [hlad2] at this; exact this
          rw [hlad1] at hx
          by_cases hj2m : j.val = 2 * advM n
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hj2m, ?_⟩)))
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [attR]
            · omega
            · exact hy'
          · refine Or.inr (Or.inl ⟨⟨j.val + 1, by omega⟩, Or.inr rfl, ?_⟩)
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
            · rw [hlad1]; dsimp; omega
            · rw [hlad2]; exact hy'
        · have hy' : w.1.2.val = if r = 0 then 1 else 0 := by
            have := (congr_arg Fin.val hy).symm; rw [hlad2] at this; exact this
          rw [hlad1] at hx
          by_cases hj0 : j.val = 0
          · refine Or.inr (Or.inr (Or.inl ⟨hj0, ?_⟩))
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [attL]
            · omega
            · exact hy'
          · refine Or.inr (Or.inl ⟨⟨j.val - 1, by omega⟩, Or.inl (by dsimp; omega), ?_⟩)
            apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
            · rw [hlad1]; dsimp; omega
            · rw [hlad2]; exact hy'
      · rintro (⟨r', hr', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨hj0, rfl⟩ | ⟨hj2m, rfl⟩ | ⟨hr0, hjm, rfl⟩)
        · left; refine ⟨rfl, ?_⟩
          fin_cases r <;> fin_cases r'
          · exact absurd rfl hr'
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact absurd rfl hr'
        · right; refine ⟨rfl, ?_⟩
          rcases hj' with h1 | h2
          · exact Or.inr (by dsimp only at h1 ⊢; rw [hlad1, hlad1]; omega)
          · exact Or.inl (by dsimp only at h2 ⊢; rw [hlad1, hlad1]; omega)
        · right; exact ⟨rfl, Or.inr (by dsimp only at hj0 ⊢; rw [hlad1]; dsimp [attL]; omega)⟩
        · right; exact ⟨rfl, Or.inl (by dsimp only at hj2m ⊢; rw [hlad1]; dsimp [attR]; omega)⟩
        · subst hr0; left
          exact ⟨Fin.ext (by dsimp only at hjm ⊢; rw [hlad1]; dsimp [vT]; omega),
            Or.inl (by rw [hlad2]; rfl)⟩
    tendril_adj_iff := by
      intro w
      have hw := (mem_advR1_union_advR2_iff n w.1).mp (Finset.mem_coe.mp w.2)
      change (squareGridGraph (advS n) (advS n)).Adj vT.1 w.1 ↔ _
      rw [squareGridGraph_adj_iff]
      constructor
      · intro hadj
        rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
        · have hx' : w.1.1.val = advA n + advM n := (congr_arg Fin.val hx).symm
          dsimp [vT] at hy
          right
          exact Subtype.ext (Prod.ext (Fin.ext hx') (Fin.ext (by dsimp [attT]; omega)))
        · have hx' : w.1.1.val = advA n + advM n := (congr_arg Fin.val hx).symm
          dsimp [vT] at hy
          left
          apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
          · rw [hlad1]; dsimp; omega
          · rw [hlad2]; dsimp; omega
        · have hy' : w.1.2.val = 2 := (congr_arg Fin.val hy).symm
          dsimp [vT] at hx
          rcases hw with h | ⟨_, _, _⟩ | ⟨_, _⟩ | hrt | ⟨_, _, _⟩
          · omega
          · omega
          · omega
          · rw [inRT_iff] at hrt; rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · omega
        · have hy' : w.1.2.val = 2 := (congr_arg Fin.val hy).symm
          dsimp [vT] at hx
          rcases hw with h | ⟨_, _, _⟩ | ⟨_, _⟩ | hrt | ⟨_, _, _⟩
          · omega
          · omega
          · omega
          · rw [inRT_iff] at hrt; rcases hrt.2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · omega
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, Or.inr (by rw [hlad2]; rfl)⟩
        · exact Or.inl ⟨rfl, Or.inl (by dsimp [vT, attT])⟩
    no_direct_LR := by
      intro u hu v hv hadj
      simp only [RL, RR, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      change (squareGridGraph (advS n) (advS n)).Adj u.1 v.1 at hadj
      rw [squareGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
      · have := congr_arg Fin.val hx; omega
      · omega
      · omega
    no_direct_LT := by
      intro u hu v hv hadj
      simp only [RL, RT, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [inRT_iff] at hv
      change (squareGridGraph (advS n) (advS n)).Adj u.1 v.1 at hadj
      rw [squareGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
      · have := congr_arg Fin.val hx; omega
      · omega
      · omega
    no_direct_RT := by
      intro u hu v hv hadj
      simp only [RR, RT, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [inRT_iff] at hv
      change (squareGridGraph (advS n) (advS n)).Adj u.1 v.1 at hadj
      rw [squareGridGraph_adj_iff] at hadj
      rcases hadj with ⟨hx, _⟩ | ⟨_, hx | hx⟩
      · have := congr_arg Fin.val hx; omega
      · omega
      · omega
    regionL_card_lt := by
      rw [hcardRL, hcardV_eq, hA, hS, hM]
      set k : ℕ := n + 1
      have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : (0 : ℝ) < (48 * (k : ℝ) + 1) ^ 2 := by positivity
      push_cast
      nlinarith only [hk, hε12, hsq]
    regionR_card_lt := by
      rw [hcardRR, hcardV_eq, hL, hS, hM]
      set k : ℕ := n + 1
      have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : (0 : ℝ) < (48 * (k : ℝ) + 1) ^ 2 := by positivity
      have hsub : 144 * k + 3 - 1 = 144 * k + 2 := by omega
      rw [hsub]
      push_cast
      nlinarith only [hk, hε12, hsq]
    regionT_card_lt := by
      rw [hcardRT, hcardV_eq, advMassT_eq, hM]
      set k : ℕ := n + 1
      have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hsq : (0 : ℝ) < (48 * (k : ℝ) + 1) ^ 2 := by positivity
      have hle : (3456 * k ^ 2 - 108 * k - 3 : ℕ) ≤ 3456 * k ^ 2 :=
        (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      have hle' : ((3456 * k ^ 2 - 108 * k - 3 : ℕ) : ℝ) ≤ 3456 * (k : ℝ) ^ 2 := by
        exact_mod_cast hle
      push_cast
      nlinarith only [hk, hε12, hsq, hle']
  }

/-- Exact 180-degree isomorphism identifying `G_n[R₂ⁿ ∪ R₃ⁿ]` with `G_n[R₁ⁿ ∪ R₂ⁿ]`. -/
def advMerge23IsoMerge12 (n : ℕ) :
    (advGrid n).induce ((advR2 n ∪ advR3 n : Finset _) : Set _) ≃g
      (advGrid n).induce ((advR1 n ∪ advR2 n : Finset _) : Set _) where
  toFun p := ⟨advRot n p.1, by
    have hp := p.2
    simp only [Finset.mem_coe, Finset.mem_union, mem_advR1_iff, mem_advR2_iff,
      mem_advR3_iff] at hp ⊢
    rw [advColor_rot]
    rcases hp with h | h <;> rw [h] <;> simp⟩
  invFun p := ⟨advRot n p.1, by
    have hp := p.2
    simp only [Finset.mem_coe, Finset.mem_union, mem_advR1_iff, mem_advR2_iff,
      mem_advR3_iff] at hp ⊢
    rw [advColor_rot]
    rcases hp with h | h <;> rw [h] <;> simp⟩
  left_inv p := Subtype.ext (advRot_invol n p.1)
  right_inv p := Subtype.ext (advRot_invol n p.1)
  map_rel_iff' := fun {u v} => advRot_adj_iff n u.1 v.1

end HighwayEmbedding

section MainTheorem

/-- Elementary exponential comparison: `exp(n) ≤ (3 / 4) * (9 / 8)^(9 (n + 1))` for all `n : ℕ`.
-/
theorem exp_le_three_fourths_mul_nine_eighths_pow (n : ℕ) :
    Real.exp (n : ℝ) ≤ (3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (advM n / 2) := by
  have hexp1 : Real.exp 1 ≤ ((9 : ℝ) / 8) ^ 9 := by
    have hlt := Real.exp_one_lt_d9
    norm_num at hlt ⊢
    linarith
  have hbase : (1 : ℝ) ≤ (3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ 9 := by norm_num
  have hdiv : advM n / 2 = 9 * n + 9 := by rw [advM_eq]; omega
  rw [hdiv, pow_add]
  have hpow : Real.exp (n : ℝ) ≤ (((9 : ℝ) / 8) ^ 9) ^ n := by
    have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 n
  rw [← pow_mul] at hpow
  have hnn : (0 : ℝ) ≤ ((9 : ℝ) / 8) ^ (9 * n) := by positivity
  calc Real.exp (n : ℝ) ≤ ((9 : ℝ) / 8) ^ (9 * n) := hpow
    _ = 1 * ((9 : ℝ) / 8) ^ (9 * n) := (one_mul _).symm
    _ ≤ ((3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ 9) * ((9 : ℝ) / 8) ^ (9 * n) :=
        mul_le_mul_of_nonneg_right hbase hnn
    _ = (3 / 4 : ℝ) * (((9 : ℝ) / 8) ^ (9 * n) * ((9 : ℝ) / 8) ^ 9) := by ring

/-- One-step escape probability bound for `advPartition n ε` under Reversible ReCom:
`ℙ[ReCom(P_n) ≠ P_n] ≤ (4 / 3) * (8 / 9)^⌊advM n / 2⌋`. -/
theorem advPartition_escapeProb_le (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε12 : ε < 1 / 12) :
    escapeProb (reversibleReComChain (advGrid n) 3 (by decide) ε) (advPartition n hε0) ≤
      (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (advM n / 2) := by
  let hH := advMerge12Highway n hε0 hε12
  have hS3 : 3 ≤ advS n := by rw [advS_eq]; omega
  have hSsq_pos : 0 < advS n * advS n / 3 :=
    Nat.div_pos (le_trans hS3 (Nat.le_mul_of_pos_right _ (by omega))) (by decide)
  have hne12 : advR1 n ≠ advR2 n := fun h => by
    have hpos : 0 < (advR1 n).card := by rw [advR1_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have c1 := (mem_advR1_iff n p).mp hp
    have c2 := (mem_advR2_iff n p).mp (h ▸ hp)
    rw [c1] at c2; exact absurd c2 (by decide)
  have hne13 : advR1 n ≠ advR3 n := fun h => by
    have hpos : 0 < (advR1 n).card := by rw [advR1_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have c1 := (mem_advR1_iff n p).mp hp
    have c3 := (mem_advR3_iff n p).mp (h ▸ hp)
    rw [c1] at c3; exact absurd c3 (by decide)
  have hne23 : advR2 n ≠ advR3 n := fun h => by
    have hpos : 0 < (advR2 n).card := by rw [advR2_card]; exact hSsq_pos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    have c2 := (mem_advR2_iff n p).mp hp
    have c3 := (mem_advR3_iff n p).mp (h ▸ hp)
    rw [c2] at c3; exact absurd c3 (by decide)
  have hcardV : Fintype.card (Fin (advS n) × Fin (advS n)) = advS n * advS n := by
    rw [Fintype.card_prod, Fintype.card_fin]
  exact escapeProb_reversibleReCom_le_of_two_highways hH hH (advPartition n hε0)
    (advPartition_parts n hε0) hne12 hne13 hne23 (hcardV ▸ three_dvd_advS_sq n)
    (hcardV ▸ advR1_card n) (hcardV ▸ advR2_card n) (hcardV ▸ advR3_card n)
    (not_partsAdjacent_advR1_advR3 n) SimpleGraph.Iso.refl (advMerge23IsoMerge12 n)

/-- Expected-steps lower bound for `advPartition n ε`:
`𝔼[steps for ReCom to leave P_n] ≥ (3 / 4) * (9 / 8)^⌊advM n / 2⌋ ≥ exp(n)`. -/
theorem advPartition_expectedSteps_ge_exp (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε12 : ε < 1 / 12) :
    ENNReal.ofReal (Real.exp (n : ℝ)) ≤
      expectedStepsToLeave (reversibleReComChain (advGrid n) 3 (by decide) ε)
        (advPartition n hε0) := by
  have hesc := advPartition_escapeProb_le n hε0 hε12
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (advM n / 2) := by positivity
  have hge := expectedStepsToLeave_ge_of_escapeProb_le _ (advPartition n hε0) hpos hesc
  have hinv : ((4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (advM n / 2))⁻¹ =
      (3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (advM n / 2) := by
    rw [mul_inv, inv_div, ← inv_pow, inv_div]
  rw [hinv] at hge
  exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_three_fourths_mul_nine_eighths_pow n)) hge

/-- **Theorem 8 (`thm:main`, Micah Gold 2026)**:
For any fixed balance tolerance `ε ∈ [0, 1 / 12)`, there exists an infinite family
`{(G_n, P_n)}_{n ≥ 1}` of planar square grid graphs `G_n = squareGridGraph (S n) (S n)` with
`ε`-balanced 3-partitions `P_n` and ladder half-lengths `m(n) = Θ(n)` (`18 n ≤ m(n) ≤ 36 n`)
such that:
1. Each `G_n` is connected and admits a non-crossing straight-line planar embedding.
2. Each `P_n` is an `ε`-balanced 3-partition of `G_n`.
3. The one-step Reversible ReCom escape probability from `P_n` is at most
   `(4 / 3) * (8 / 9)^⌊m(n) / 2⌋`.
4. The expected number of steps for Reversible ReCom to leave `P_n` is at least
   `(3 / 4) * (9 / 8)^⌊m(n) / 2⌋` and at least `exp(n)`. -/
theorem exists_adversarial_recom_family :
    ∀ ε : ℝ, 0 ≤ ε → ε < 1 / 12 →
      ∃ (S m : ℕ → ℕ) (P : ∀ n : ℕ, BalancedPartition (squareGridGraph (S n) (S n)) 3 ε),
        (∀ n : ℕ, 1 ≤ n →
          (squareGridGraph (S n) (S n)).Connected ∧
          18 * n ≤ m n ∧ m n ≤ 36 * n ∧
          escapeProb (reversibleReComChain (squareGridGraph (S n) (S n)) 3 (by decide) ε) (P n) ≤
            (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (m n / 2) ∧
          ENNReal.ofReal ((3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (m n / 2)) ≤
            expectedStepsToLeave
              (reversibleReComChain (squareGridGraph (S n) (S n)) 3 (by decide) ε) (P n) ∧
          ENNReal.ofReal (Real.exp (n : ℝ)) ≤
            expectedStepsToLeave
              (reversibleReComChain (squareGridGraph (S n) (S n)) 3 (by decide) ε) (P n)) := by
  intro ε hε0 hε12
  refine ⟨advS, advM, fun n => advPartition n hε0, fun n hn => ?_⟩
  have hSpos : 0 < advS n := by rw [advS_eq]; omega
  have hesc := advPartition_escapeProb_le n hε0 hε12
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (advM n / 2) := by positivity
  have hge := expectedStepsToLeave_ge_of_escapeProb_le _ (advPartition n hε0) hpos hesc
  have hinv : ((4 / 3 : ℝ) * ((8 : ℝ) / 9) ^ (advM n / 2))⁻¹ =
      (3 / 4 : ℝ) * ((9 : ℝ) / 8) ^ (advM n / 2) := by
    rw [mul_inv, inv_div, ← inv_pow, inv_div]
  rw [hinv] at hge
  refine ⟨squareGridGraph_connected hSpos hSpos, ?_, ?_, hesc, hge,
    advPartition_expectedSteps_ge_exp n hε0 hε12⟩
  · rw [advM_eq]; omega
  · rw [advM_eq]; omega

/-- Concrete intended-domain non-vacuity witness: at `n = 1` and `ε = 1 / 24`, the `291 × 291`
square grid graph `advGrid 1` carries an explicit `1 / 24`-balanced 3-partition `advPartition 1`
whose merge `R₁¹ ∪ R₂¹` is a concrete `HighwayGraph` of ladder half-length `36`. -/
theorem witness_n1_highway_and_partition :
    advS 1 = 291 ∧ advM 1 = 36 ∧
      (advR1 1).card = 28227 ∧ (advR2 1).card = 28227 ∧ (advR3 1).card = 28227 ∧
      Nonempty (HighwayGraph
        ((advR1 1 ∪ advR2 1 : Finset _) : Set (Fin (advS 1) × Fin (advS 1)))
        (advM 1) (1 / 24 : ℝ)) := by
  refine ⟨by rw [advS_eq], by rw [advM_eq], ?_, ?_, ?_,
    ⟨advMerge12Highway 1 (by norm_num) (by norm_num)⟩⟩
  · rw [advR1_card, advS_eq]
  · rw [advR2_card, advS_eq]
  · rw [advR3_card, advS_eq]

end MainTheorem

end Papers.arxiv_2606_01333
