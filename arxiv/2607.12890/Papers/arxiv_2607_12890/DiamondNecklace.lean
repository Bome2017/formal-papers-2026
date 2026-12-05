module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.BasicBounds

/-!
# Zero Forcing and Independence Numbers of Diamond Necklaces (`arXiv:2607.12890v1`)

Formalizes Lemma `\label{Ncubic}` of Jorge Lozano, Shahla Nasserasr, and Thomas Wall,
*"Claw-free cubic graphs and zero forcing"*: for every $m \ge 2$, the diamond necklace $N_m$
on $4m$ vertices satisfies
$$Z(N_m) = m + 2 = \frac{1}{4}|V(N_m)| + 2 \quad \text{and} \quad
  \alpha(N_m) = \left\lfloor \frac{3m}{2} \right\rfloor =
  \left\lfloor \frac{3}{8}|V(N_m)| \right\rfloor.$$

## Main declarations

- `diamondNecklace_zeroForcingNumber`: $Z(N_m) = m + 2$ for every $m \ge 2$.
- `diamondNecklace_indepNum`: $\alpha(N_m) = 3m / 2$ for every $m \ge 2$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

section DiamondNecklaceInvariants

private lemma diamondNecklace_adj_two_three {m : ℕ} (k : Fin m) (u : Fin m × Fin 4)
    (hadj : (diamondNecklace m).Adj u (k, 2)) (hu3 : u ≠ (k, 3)) :
    (diamondNecklace m).Adj u (k, 3) := by
  rcases hadj with ⟨h1, _, _⟩ | ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
  · refine Or.inl ⟨h1, fun heq ↦ hu3 (Prod.ext h1 heq), ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> dsimp at h <;> cases h
  · exfalso; cases h3
  · exfalso; cases h2

private lemma diamondNecklace_adj_zero_cases {m : ℕ} (k : Fin m) (u : Fin m × Fin 4)
    (hadj : (diamondNecklace m).Adj u (k, 0)) :
    u = (k, 2) ∨ u = (k, 3) ∨ (u.1 ≠ k ∧ u.1.val = (k.val + 1) % m ∧ u.2 = 1) := by
  rcases u with ⟨ku, ju⟩
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨hne, ⟨_, _, h3⟩ | ⟨h1, _, h3⟩⟩
  · fin_cases ju <;> simp at h2 h3
    · exact Or.inl (Prod.ext h1 rfl)
    · exact Or.inr (Or.inl (Prod.ext h1 rfl))
  · cases h3
  · exact Or.inr (Or.inr ⟨hne, h1, h3⟩)

private lemma diamondNecklace_adj_one_cases {m : ℕ} (k : Fin m) (u : Fin m × Fin 4)
    (hadj : (diamondNecklace m).Adj u (k, 1)) :
    u = (k, 2) ∨ u = (k, 3) ∨ (u.1 ≠ k ∧ k.val = (u.1.val + 1) % m ∧ u.2 = 0) := by
  rcases u with ⟨ku, ju⟩
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨hne, ⟨h1, h2, _⟩ | ⟨_, h2, _⟩⟩
  · fin_cases ju <;> simp at h2 h3
    · exact Or.inl (Prod.ext h1 rfl)
    · exact Or.inr (Or.inl (Prod.ext h1 rfl))
  · exact Or.inr (Or.inr ⟨hne, h1, h2⟩)
  · cases h2

private lemma diamondNecklace_mid_nonempty_of_isZeroForcingSet {m : ℕ}
    {B : Set (Fin m × Fin 4)} (hB : (diamondNecklace m).IsZeroForcingSet B) (k : Fin m) :
    (k, 2) ∈ B ∨ (k, 3) ∈ B := by
  by_contra hnone; push Not at hnone; obtain ⟨h2B, h3B⟩ := hnone
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  rcases le_total (forcingTime B L (k, 2)) (forcingTime B L (k, 3)) with hle | hle
  · obtain ⟨u, hadj, hlt, hun⟩ := exists_forcingTime_witness hL huniv h2B
    have hu3 : u ≠ (k, 3) := fun heq ↦ by rw [heq] at hlt; omega
    have hlt' := hun (k, 3) (diamondNecklace_adj_two_three k u hadj hu3) (fun h ↦ by cases h)
    omega
  · obtain ⟨u, hadj, hlt, hun⟩ := exists_forcingTime_witness hL huniv h3B
    have hadj2 : (diamondNecklace m).Adj u (k, 2) := by
      rcases hadj with ⟨h1, _, _⟩ | ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
      · refine Or.inl ⟨h1, fun heq ↦ by rw [(Prod.ext h1 heq : u = (k, 2))] at hlt; omega, ?_⟩
        rintro (⟨_, h⟩ | ⟨_, h⟩) <;> dsimp at h <;> cases h
      · exfalso; cases h3
      · exfalso; cases h2
    have hlt' := hun (k, 2) hadj2 (fun h ↦ by cases h)
    omega

private lemma diamondNecklace_zero_forced_from_next {m : ℕ} (hm : 2 ≤ m)
    {B : Set (Fin m × Fin 4)} {L : List ((Fin m × Fin 4) × (Fin m × Fin 4))}
    (hL : (diamondNecklace m).IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    (k : Fin m) (h0B : (k, 0) ∉ B) :
    let k' : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    forcingTime B L (k, 1) < forcingTime B L (k, 0) ∨
      (forcingTime B L (k', 1) < forcingTime B L (k, 0) ∧
        ∀ w, (diamondNecklace m).Adj (k', 1) w → w ≠ (k, 0) →
          forcingTime B L w < forcingTime B L (k, 0)) := by
  dsimp only; set k' : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  obtain ⟨u, hadj, hlt, hun⟩ := exists_forcingTime_witness hL huniv h0B
  rcases diamondNecklace_adj_zero_cases k u hadj with rfl | rfl | ⟨_, hmod, hu2⟩
  · exact Or.inl
      (hun (k, 1) (Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩) (fun h ↦ by cases h))
  · exact Or.inl
      (hun (k, 1) (Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩) (fun h ↦ by cases h))
  · have huk' : u = (k', 1) := Prod.ext (Fin.ext hmod) hu2; subst huk'; exact Or.inr ⟨hlt, hun⟩

private lemma diamondNecklace_one_forced_from_prev {m : ℕ} (hm : 2 ≤ m)
    {B : Set (Fin m × Fin 4)} {L : List ((Fin m × Fin 4) × (Fin m × Fin 4))}
    (hL : (diamondNecklace m).IsForcingSeq B L)
    (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    (k : Fin m) (h1B : (k, 1) ∉ B) :
    let k' : Fin m := ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    forcingTime B L (k, 0) < forcingTime B L (k, 1) ∨
      (forcingTime B L (k', 0) < forcingTime B L (k, 1) ∧
        ∀ w, (diamondNecklace m).Adj (k', 0) w → w ≠ (k, 1) →
          forcingTime B L w < forcingTime B L (k, 1)) := by
  dsimp only; set k' : Fin m := ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
  obtain ⟨u, hadj, hlt, hun⟩ := exists_forcingTime_witness hL huniv h1B
  rcases diamondNecklace_adj_one_cases k u hadj with rfl | rfl | ⟨_, hmod, hu2⟩
  · exact Or.inl
      (hun (k, 0) (Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩) (fun h ↦ by cases h))
  · exact Or.inl
      (hun (k, 0) (Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩) (fun h ↦ by cases h))
  · have hprev : u.1.val = (k.val + (m - 1)) % m := by
      have hstep : (u.1.val + 1 + (m - 1)) % m = (k.val + (m - 1)) % m :=
        calc (u.1.val + 1 + (m - 1)) % m
            = ((u.1.val + 1) % m + (m - 1)) % m := (Nat.mod_add_mod _ _ _).symm
          _ = (k.val + (m - 1)) % m := by rw [← hmod]
      rw [show u.1.val + 1 + (m - 1) = u.1.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt u.1.isLt] at hstep; exact hstep
    have huk' : u = (k', 0) := Prod.ext (Fin.ext hprev) hu2; subst huk'; exact Or.inr ⟨hlt, hun⟩

private def diamondNecklaceUpperSet (m : ℕ) : Set (Fin m × Fin 4) :=
  {x | x.1.val = 0 ∧ x.2 ≠ 3 ∨ 1 ≤ x.1.val ∧ x.2 = 2}

private lemma diamondNecklaceUpperSet_ncard {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklaceUpperSet m).ncard = m + 2 := by
  classical
  have hfin : diamondNecklaceUpperSet m =
      ((Finset.univ.filter fun x : Fin m × Fin 4 ↦
        x.1.val = 0 ∧ x.2 ≠ 3 ∨ 1 ≤ x.1.val ∧ x.2 = 2 : Finset (Fin m × Fin 4)) :
        Set (Fin m × Fin 4)) := by ext x; simp [diamondNecklaceUpperSet]
  rw [hfin, Set.ncard_coe_finset]
  have hsplit : (Finset.univ.filter fun x : Fin m × Fin 4 ↦
      x.1.val = 0 ∧ x.2 ≠ 3 ∨ 1 ≤ x.1.val ∧ x.2 = 2).card =
      ∑ k : Fin m, (Finset.univ.filter fun j : Fin 4 ↦
        k.val = 0 ∧ j ≠ 3 ∨ 1 ≤ k.val ∧ j = 2).card := by
    simp only [Finset.card_filter]; rw [Fintype.sum_prod_type]
  rw [hsplit]
  have h0 : Finset.univ.filter (fun k : Fin m ↦ k.val = 0) = {⟨0, by omega⟩} := by
    ext k; simp [Fin.ext_iff]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.val = 0), h0,
    Finset.sum_singleton]
  have hc0 : (Finset.univ.filter fun j : Fin 4 ↦
      (0 : ℕ) = 0 ∧ j ≠ 3 ∨ 1 ≤ (0 : ℕ) ∧ j = 2).card = 3 := by decide
  have hc_rest : ∀ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val = 0),
      (Finset.univ.filter fun j : Fin 4 ↦ k.val = 0 ∧ j ≠ 3 ∨ 1 ≤ k.val ∧ j = 2).card = 1 := by
    intro k hk; have hk0 : k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    have heq : (Finset.univ.filter fun j : Fin 4 ↦
        k.val = 0 ∧ j ≠ 3 ∨ 1 ≤ k.val ∧ j = 2) = {2} := by
      ext j; simp [hk0, show 1 ≤ k.val by omega]
    rw [heq, Finset.card_singleton]
  rw [hc0, Finset.sum_congr rfl hc_rest, Finset.sum_const, smul_eq_mul, mul_one]
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun k : Fin m ↦ k.val = 0)
  rw [h0, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcomp; omega

private lemma diamondNecklaceUpperSet_isZeroForcingSet {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklace m).IsZeroForcingSet (diamondNecklaceUpperSet m) := by
  set G := diamondNecklace m; set B := diamondNecklaceUpperSet m
  set C := G.zeroForcingClosure B
  have hfix : G.zeroForcingStep C = C := G.zeroForcingStep_zeroForcingClosure B
  have hforce : ∀ {u v : Fin m × Fin 4}, u ∈ C → G.Adj u v →
      (∀ w, G.Adj u w → w ∉ C → w = v) → v ∈ C := by
    intro u v hu hadj hun; by_cases hmem : v ∈ C
    · exact hmem
    · rw [← hfix]; exact (G.mem_zeroForcingStep C v).mpr (Or.inr ⟨u, hu, hmem, hadj, hun⟩)
  have h0 : ∀ j : Fin 4, ((⟨0, by omega⟩ : Fin m), j) ∈ C := by
    have h00 : ((⟨0, by omega⟩ : Fin m), (0 : Fin 4)) ∈ C :=
      G.subset_zeroForcingClosure B (Or.inl ⟨rfl, by dsimp; decide⟩)
    have h01 : ((⟨0, by omega⟩ : Fin m), (1 : Fin 4)) ∈ C :=
      G.subset_zeroForcingClosure B (Or.inl ⟨rfl, by dsimp; decide⟩)
    have h02 : ((⟨0, by omega⟩ : Fin m), (2 : Fin 4)) ∈ C :=
      G.subset_zeroForcingClosure B (Or.inl ⟨rfl, by dsimp; decide⟩)
    have h03 : ((⟨0, by omega⟩ : Fin m), (3 : Fin 4)) ∈ C := by
      refine hforce h02 (Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩) ?_
      intro ⟨kw, jw⟩ hadj hwC
      rcases hadj with ⟨h1, _, _⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
      · dsimp only at h1; fin_cases jw
        · exact absurd (by rw [← h1]; exact h00) hwC
        · exact absurd (by rw [← h1]; exact h01) hwC
        · exact absurd (by rw [← h1]; exact h02) hwC
        · rw [← h1]; rfl
      · exfalso; cases h2
      · exfalso; cases h3
    intro j; fin_cases j <;> assumption
  have hind : ∀ r (hr : r < m), ∀ j : Fin 4, ((⟨r, hr⟩ : Fin m), j) ∈ C := by
    intro r; induction r with
    | zero => intro _ j; exact h0 j
    | succ r ih =>
      intro hr; have hprev : ∀ j : Fin 4, ((⟨r, by omega⟩ : Fin m), j) ∈ C := ih (by omega)
      have hk2 : ((⟨r + 1, hr⟩ : Fin m), (2 : Fin 4)) ∈ C :=
        G.subset_zeroForcingClosure B (Or.inr ⟨by dsimp; omega, rfl⟩)
      have hk1 : ((⟨r + 1, hr⟩ : Fin m), (1 : Fin 4)) ∈ C := by
        refine hforce (hprev 0)
          (Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            Or.inl ⟨by simp [Nat.mod_eq_of_lt hr], rfl, rfl⟩⟩) ?_
        intro w hadj hwC
        rcases diamondNecklace_adj_zero_cases ⟨r, by omega⟩ w hadj.symm with
          rfl | rfl | ⟨_, hmod, hw2⟩
        · exact absurd (hprev 2) hwC
        · exact absurd (hprev 3) hwC
        · refine Prod.ext (Fin.ext ?_) hw2; dsimp at hmod ⊢; rw [hmod, Nat.mod_eq_of_lt hr]
      have hk3 : ((⟨r + 1, hr⟩ : Fin m), (3 : Fin 4)) ∈ C := by
        refine hforce hk1 (Or.inl ⟨rfl, (by decide : (1 : Fin 4) ≠ 3), by dsimp; decide⟩) ?_
        intro w hadj hwC
        rcases diamondNecklace_adj_one_cases ⟨r + 1, hr⟩ w hadj.symm with
          rfl | rfl | ⟨_, hmod, hw2⟩
        · exact absurd hk2 hwC
        · rfl
        · have hw1 : w.1.val = r := by
            dsimp at hmod
            have hstep : (w.1.val + 1 + (m - 1)) % m = (r + 1 + (m - 1)) % m :=
              calc (w.1.val + 1 + (m - 1)) % m
                  = ((w.1.val + 1) % m + (m - 1)) % m := (Nat.mod_add_mod _ _ _).symm
                _ = (r + 1 + (m - 1)) % m := by rw [← hmod]
            rw [show w.1.val + 1 + (m - 1) = w.1.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt w.1.isLt, show r + 1 + (m - 1) = r + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hstep; exact hstep
          exact absurd ((Prod.ext (Fin.ext hw1) hw2 : w = (⟨r, by omega⟩, 0)) ▸ hprev 0) hwC
      have hk0 : ((⟨r + 1, hr⟩ : Fin m), (0 : Fin 4)) ∈ C := by
        refine hforce hk2 (Or.inl ⟨rfl, (by decide : (2 : Fin 4) ≠ 0), by dsimp; decide⟩) ?_
        intro ⟨kw, jw⟩ hadj hwC
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
        · dsimp only at h1; fin_cases jw
          · rw [← h1]; rfl
          · exact absurd (by rw [← h1]; exact hk1) hwC
          · exact absurd (by rw [← h1]; exact hk2) hwC
          · exact absurd (by rw [← h1]; exact hk3) hwC
        · exfalso; cases h2
        · exfalso; cases h3
      intro j; fin_cases j <;> assumption
  exact Set.eq_univ_iff_forall.mpr fun ⟨k, j⟩ ↦ hind k.val k.isLt j

/-- For every `m ≥ 2`, the diamond necklace `diamondNecklace m` ($N_m$) has zero forcing number
`m + 2`. -/
theorem diamondNecklace_zeroForcingNumber {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklace m).zeroForcingNumber = m + 2 := by
  classical
  refine le_antisymm ?_ ?_
  · exact (diamondNecklaceUpperSet_ncard hm) ▸
      (diamondNecklace m).zeroForcingNumber_le_of_isZeroForcingSet
        (diamondNecklaceUpperSet_isZeroForcingSet hm)
  · rw [le_zeroForcingNumber_iff]
    intro B hB; by_contra hlt; have hB_le : B.ncard ≤ m + 1 := by omega
    let fib (k : Fin m) : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ (k, j) ∈ B
    have hB_sum : B.ncard = ∑ k : Fin m, (fib k).card := by
      let Bfin : Finset (Fin m × Fin 4) := Finset.univ.filter fun x : Fin m × Fin 4 ↦ x.2 ∈ fib x.1
      have hfin : B = (Bfin : Set (Fin m × Fin 4)) := by ext ⟨k, j⟩; simp [Bfin, fib]
      rw [hfin, Set.ncard_coe_finset]; simp only [Bfin, Finset.card_filter]
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
    have hfib_pos : ∀ k : Fin m, 1 ≤ (fib k).card := fun k ↦ by
      rcases diamondNecklace_mid_nonempty_of_isZeroForcingSet hB k with h2 | h3
      · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩
    have hex_k0 : ∃ k₀ : Fin m, ∀ k : Fin m, k ≠ k₀ → (fib k).card = 1 := by
      by_cases hall1 : ∀ k : Fin m, (fib k).card = 1
      · exact ⟨⟨0, by omega⟩, fun k _ ↦ hall1 k⟩
      · push Not at hall1; obtain ⟨k₀, hk₀⟩ := hall1
        have hk₀_ge2 : 2 ≤ (fib k₀).card := by have := hfib_pos k₀; omega
        refine ⟨k₀, fun k hkk₀ ↦ ?_⟩; by_contra hk1
        have hk_ge2 : 2 ≤ (fib k).card := by have := hfib_pos k; omega
        have hdecomp : ∑ i : Fin m, (fib i).card =
            (fib k₀).card + (fib k).card + ∑ i ∈ (Finset.univ.erase k₀).erase k, (fib i).card := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ k⟩)]; omega
        have hrest : m - 2 ≤ ∑ i ∈ (Finset.univ.erase k₀).erase k, (fib i).card :=
          (by simp [Finset.card_erase_of_mem, hkk₀]; omega :
            m - 2 ≤ ∑ _i ∈ (Finset.univ.erase k₀).erase k, 1).trans
            (Finset.sum_le_sum fun i _ ↦ hfib_pos i)
        omega
    obtain ⟨k₀, hk₀_unique⟩ := hex_k0
    have hk₀_le2 : (fib k₀).card ≤ 2 := by
      have hdecomp : ∑ i : Fin m, (fib i).card =
          (fib k₀).card + ∑ i ∈ Finset.univ.erase k₀, (fib i).card :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
      have hrest : ∑ i ∈ Finset.univ.erase k₀, (fib i).card = m - 1 :=
        (Finset.sum_congr rfl fun i hi ↦ hk₀_unique i (Finset.ne_of_mem_erase hi)).trans
          (by simp [Finset.card_erase_of_mem])
      omega
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
    have hadj_in : ∀ (k : Fin m) (j₁ j₂ : Fin 4), j₁ ≠ j₂ →
        ¬ (j₁ = 0 ∧ j₂ = 1 ∨ j₁ = 1 ∧ j₂ = 0) → (diamondNecklace m).Adj (k, j₁) (k, j₂) :=
      fun _ _ _ h1 h2 ↦ Or.inl ⟨rfl, h1, h2⟩
    have hcard1_props : ∀ k : Fin m, (fib k).card = 1 →
        (k, 0) ∉ B ∧ (k, 1) ∉ B ∧ ((k, 2) ∉ B ∨ (k, 3) ∉ B) := by
      intro k hk1
      have hnot_pair : ∀ (a b : Fin 4), a ≠ b → (k, a) ∈ B → (k, b) ∈ B → False := by
        intro a b hab haB hbB
        have hsub : ({a, b} : Finset (Fin 4)) ⊆ fib k := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab] at this; omega
      refine ⟨fun h0B ↦ ?_, fun h1B ↦ ?_, ?_⟩
      · rcases diamondNecklace_mid_nonempty_of_isZeroForcingSet hB k with h2B | h3B
        · exact hnot_pair 0 2 (by decide) h0B h2B
        · exact hnot_pair 0 3 (by decide) h0B h3B
      · rcases diamondNecklace_mid_nonempty_of_isZeroForcingSet hB k with h2B | h3B
        · exact hnot_pair 1 2 (by decide) h1B h2B
        · exact hnot_pair 1 3 (by decide) h1B h3B
      · by_contra hboth; push Not at hboth; exact hnot_pair 2 3 (by decide) hboth.1 hboth.2
    have hnot_triple : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        (k₀, a) ∈ B → (k₀, b) ∈ B → (k₀, c) ∈ B → False := by
      intro a b c hab hac hbc haB hbB hcB
      have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ fib k₀ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this; omega
    have hk₀_not_both : (k₀, 0) ∉ B ∨ (k₀, 1) ∉ B := by
      by_contra hboth; push Not at hboth
      rcases diamondNecklace_mid_nonempty_of_isZeroForcingSet hB k₀ with h2B | h3B
      · exact hnot_triple 0 1 2 (by decide) (by decide) (by decide) hboth.1 hboth.2 h2B
      · exact hnot_triple 0 1 3 (by decide) (by decide) (by decide) hboth.1 hboth.2 h3B
    let idx (r : ℕ) : Fin m := ⟨(k₀.val + r) % m, Nat.mod_lt _ (by omega)⟩
    have hidx0 : idx 0 = k₀ := Fin.ext (by simp [idx, Nat.mod_eq_of_lt k₀.isLt])
    have hidxm : idx m = k₀ := Fin.ext (by simp [idx, Nat.mod_eq_of_lt k₀.isLt])
    have hidx_ne : ∀ r, 1 ≤ r → r < m → idx r ≠ k₀ := by
      intro r hr1 hrm heq; have hval := congrArg Fin.val heq; simp only [idx] at hval
      have h1 : (k₀.val + r) % m = (k₀.val + 0) % m := by
        simpa [Nat.mod_eq_of_lt k₀.isLt] using hval
      have h2 : (k₀.val + r + (m - k₀.val)) % m = (k₀.val + 0 + (m - k₀.val)) % m := by
        rw [Nat.add_mod (k₀.val + r), h1, ← Nat.add_mod]
      rw [show k₀.val + r + (m - k₀.val) = r + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hrm, show k₀.val + 0 + (m - k₀.val) = m by omega, Nat.mod_self] at h2
      omega
    have hidx_next : ∀ r,
        (⟨((idx r).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx (r + 1) :=
      fun r ↦ Fin.ext (by dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc])
    have hidx_prev : ∀ r,
        (⟨((idx (r + 1)).val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx r :=
      fun r ↦ Fin.ext (by
        dsimp only [idx]; rw [Nat.mod_add_mod,
          show k₀.val + (r + 1) + (m - 1) = (k₀.val + r) + m by omega, Nat.add_mod_right])
    have hmod_inv : ∀ (a b : Fin m), (a.val + 1) % m = b.val → a.val = (b.val + (m - 1)) % m := by
      intro a b hmod
      have hstep : (a.val + 1 + (m - 1)) % m = (b.val + (m - 1)) % m :=
        calc (a.val + 1 + (m - 1)) % m
            = ((a.val + 1) % m + (m - 1)) % m := (Nat.mod_add_mod _ _ _).symm
          _ = (b.val + (m - 1)) % m := by rw [← hmod]
      rw [show a.val + 1 + (m - 1) = a.val + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.isLt] at hstep; exact hstep
    have hlt_of_mid : ∀ (b : Bool) (k : Fin m) (T : ℕ),
        (k, if b then (1 : Fin 4) else 0) ∉ B → ((k, 2) ∉ B ∨ (k, 3) ∉ B) →
        forcingTime B L (k, 2) < T → forcingTime B L (k, 3) < T →
        T ≤ forcingTime B L (if b then (⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩, 1)
          else (⟨(k.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩, 0)) →
        forcingTime B L (k, if b then (1 : Fin 4) else 0) < T := by
      intro b k T _ hmidB hlt2 hlt3 hoth_ge; by_contra hge
      obtain ⟨q, hq_mem, hqB⟩ : ∃ q ∈ ({2, 3} : Finset (Fin 4)), (k, q) ∉ B := by
        rcases hmidB with h2 | h3
        · exact ⟨2, by simp, h2⟩
        · exact ⟨3, by simp, h3⟩
      obtain ⟨u, hadj, hlt_u, hun⟩ := exists_forcingTime_witness hL huniv hqB
      have hq_lt_T : forcingTime B L (k, q) < T := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with rfl | rfl <;> assumption
      rcases u with ⟨ku, ju⟩
      have hku : ku = k := by
        rcases hadj with ⟨h1, _, _⟩ | ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
        · exact h1
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl <;> cases h3
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl <;> cases h2
      subst hku
      have hne_q : ∀ p : Fin 4, p ∈ ({0, 1} : Finset (Fin 4)) → (ku, p) ≠ (ku, q) := by
        intro p hp h; have hs := congrArg Prod.snd h; dsimp at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq_mem
        rcases hp with rfl | rfl <;> rcases hq_mem with rfl | rfl <;> cases hs
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hge hoth_ge ⊢
      · fin_cases ju <;> dsimp at hlt_u hun ⊢
        · omega
        · let prev_k : Fin m := ⟨(ku.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
          have hne_prev : ku ≠ prev_k := fun heq ↦ by
            have hval := congrArg Fin.val heq; dsimp [prev_k] at hval
            have h2 : (ku.val + 1) % m = (ku.val + (m - 1) + 1) % m :=
              calc (ku.val + 1) % m = ((ku.val + (m - 1)) % m + 1) % m := by rw [← hval]
                _ = (ku.val + (m - 1) + 1) % m := Nat.mod_add_mod _ _ _
            rw [show ku.val + (m - 1) + 1 = ku.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt ku.isLt] at h2
            by_cases hk1 : ku.val + 1 < m
            · rw [Nat.mod_eq_of_lt hk1] at h2; omega
            · rw [show ku.val + 1 = m by omega, Nat.mod_self] at h2; omega
          have hmod_prev : (prev_k.val + 1) % m = ku.val := by
            dsimp [prev_k]; rw [Nat.mod_add_mod, show ku.val + (m - 1) + 1 = ku.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ku.isLt]
          have h1 := hun (prev_k, 0) (Or.inr ⟨hne_prev, Or.inr ⟨hmod_prev.symm, rfl, rfl⟩⟩)
            (fun h ↦ hne_prev (congrArg Prod.fst h).symm)
          dsimp [prev_k] at h1; omega
        · have := hun (ku, 0) (hadj_in ku 2 0 (by decide) (by decide)) (hne_q 0 (by simp)); omega
        · have := hun (ku, 0) (hadj_in ku 3 0 (by decide) (by decide)) (hne_q 0 (by simp)); omega
      · fin_cases ju <;> dsimp at hlt_u hun ⊢
        · let next_k : Fin m := ⟨(ku.val + 1) % m, Nat.mod_lt _ (by omega)⟩
          have hne_next : ku ≠ next_k := fun heq ↦ by
            have hval := congrArg Fin.val heq; dsimp [next_k] at hval
            by_cases hk1 : ku.val + 1 < m
            · rw [Nat.mod_eq_of_lt hk1] at hval; omega
            · rw [show ku.val + 1 = m by omega, Nat.mod_self] at hval; omega
          have h1 := hun (next_k, 1) (Or.inr ⟨hne_next, Or.inl ⟨rfl, rfl, rfl⟩⟩)
            (fun h ↦ hne_next (congrArg Prod.fst h).symm)
          dsimp [next_k] at h1; omega
        · omega
        · have := hun (ku, 1) (hadj_in ku 2 1 (by decide) (by decide)) (hne_q 1 (by simp)); omega
        · have := hun (ku, 1) (hadj_in ku 3 1 (by decide) (by decide)) (hne_q 1 (by simp)); omega
    have hstep_fwd : ∀ r, 1 ≤ r → r < m →
        forcingTime B L (idx r, 1) < forcingTime B L (idx (r - 1), 0) →
        forcingTime B L (idx r, 2) < forcingTime B L (idx (r - 1), 0) →
        forcingTime B L (idx r, 3) < forcingTime B L (idx (r - 1), 0) →
        forcingTime B L (idx r, 0) < forcingTime B L (idx (r - 1), 0) ∧
          forcingTime B L (idx (r + 1), 1) < forcingTime B L (idx r, 0) ∧
          forcingTime B L (idx (r + 1), 2) < forcingTime B L (idx r, 0) ∧
          forcingTime B L (idx (r + 1), 3) < forcingTime B L (idx r, 0) := by
      intro r hr1 hrm hlt1 hlt2 hlt3
      obtain ⟨h0B, h1B, hmidB⟩ := hcard1_props (idx r) (hk₀_unique (idx r) (hidx_ne r hr1 hrm))
      have hprev_eq :
          (⟨((idx r).val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx (r - 1) := by
        have := hidx_prev (r - 1); rwa [Nat.sub_add_cancel hr1] at this
      have h0_lt := hlt_of_mid false (idx r) (forcingTime B L (idx (r - 1), 0)) h0B hmidB hlt2 hlt3
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hprev_eq])
      have h0_lt_1 : forcingTime B L (idx r, 0) < forcingTime B L (idx r, 1) := by
        rcases diamondNecklace_one_forced_from_prev hm hL huniv (idx r) h1B with h | ⟨hprev1, _⟩
        · exact h
        · rw [hprev_eq] at hprev1; omega
      rcases diamondNecklace_zero_forced_from_next hm hL huniv (idx r) h0B with h10 | hf
      · omega
      · rw [hidx_next r] at hf
        exact ⟨h0_lt, hf.1,
          hf.2 (idx (r + 1), 2) (hadj_in _ 1 2 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs),
          hf.2 (idx (r + 1), 3) (hadj_in _ 1 3 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)⟩
    have hstep_bwd : ∀ r, 1 ≤ r → r < m →
        forcingTime B L (idx r, 0) < forcingTime B L (idx (r + 1), 1) →
        forcingTime B L (idx r, 2) < forcingTime B L (idx (r + 1), 1) →
        forcingTime B L (idx r, 3) < forcingTime B L (idx (r + 1), 1) →
        forcingTime B L (idx r, 1) < forcingTime B L (idx (r + 1), 1) ∧
          forcingTime B L (idx (r - 1), 0) < forcingTime B L (idx r, 1) ∧
          forcingTime B L (idx (r - 1), 2) < forcingTime B L (idx r, 1) ∧
          forcingTime B L (idx (r - 1), 3) < forcingTime B L (idx r, 1) := by
      intro r hr1 hrm hlt0 hlt2 hlt3
      obtain ⟨h0B, h1B, hmidB⟩ := hcard1_props (idx r) (hk₀_unique (idx r) (hidx_ne r hr1 hrm))
      have h1_lt := hlt_of_mid true (idx r) (forcingTime B L (idx (r + 1), 1)) h1B hmidB hlt2 hlt3
        (by simp only [↓reduceIte]; rw [hidx_next r])
      have h1_lt_0 : forcingTime B L (idx r, 1) < forcingTime B L (idx r, 0) := by
        rcases diamondNecklace_zero_forced_from_next hm hL huniv (idx r) h0B with h | ⟨hnext0, _⟩
        · exact h
        · rw [hidx_next r] at hnext0; omega
      rcases diamondNecklace_one_forced_from_prev hm hL huniv (idx r) h1B with h01 | hf
      · omega
      · have hprev_eq :
            (⟨((idx r).val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = idx (r - 1) := by
          have := hidx_prev (r - 1); rwa [Nat.sub_add_cancel hr1] at this
        rw [hprev_eq] at hf
        exact ⟨h1_lt, hf.1,
          hf.2 (idx (r - 1), 2) (hadj_in _ 0 2 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs),
          hf.2 (idx (r - 1), 3) (hadj_in _ 0 3 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)⟩
    have hcontra_from_fwd : forcingTime B L (idx 1, 1) < forcingTime B L (idx 0, 0) →
        forcingTime B L (idx 1, 2) < forcingTime B L (idx 0, 0) →
        forcingTime B L (idx 1, 3) < forcingTime B L (idx 0, 0) → (k₀, 0) ∉ B → False := by
      intro h11 h12 h13 h0_k₀
      have hind_fwd : ∀ r, 1 ≤ r → r ≤ m - 1 →
          forcingTime B L (idx r, 0) < forcingTime B L (idx 0, 0) ∧
            forcingTime B L (idx (r + 1), 1) < forcingTime B L (idx r, 0) ∧
            forcingTime B L (idx (r + 1), 2) < forcingTime B L (idx r, 0) ∧
            forcingTime B L (idx (r + 1), 3) < forcingTime B L (idx r, 0) := by
        intro r hr1 hrm1; induction r with
        | zero => omega
        | succ r ih =>
          rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hr1) with rfl | hr_pos
          · simpa using hstep_fwd 1 le_rfl (by omega) h11 h12 h13
          · obtain ⟨h0_lt, h1_lt, h2_lt, h3_lt⟩ := ih (by omega) (by omega)
            obtain ⟨hs0, hs1, hs2, hs3⟩ :=
              hstep_fwd (r + 1) (by omega) (by omega) h1_lt h2_lt h3_lt
            exact ⟨hs0.trans h0_lt, hs1, hs2, hs3⟩
      obtain ⟨hm1_0, hm_1, hm_2, hm_3⟩ := hind_fwd (m - 1) (by omega) le_rfl
      rw [show m - 1 + 1 = m by omega, hidxm] at hm_1 hm_2 hm_3; rw [hidx0] at hm1_0
      have hk₀_1_B : (k₀, 1) ∈ B := by
        by_contra h1_notB
        rcases diamondNecklace_one_forced_from_prev hm hL huniv k₀ h1_notB with h01 | ⟨hprev, _⟩
        · omega
        · change forcingTime B L (idx (m - 1), 0) < forcingTime B L (k₀, 1) at hprev; omega
      have hmid_notB : (k₀, 2) ∉ B ∨ (k₀, 3) ∉ B := by
        by_contra hboth; push Not at hboth
        exact hnot_triple 1 2 3 (by decide) (by decide) (by decide) hk₀_1_B hboth.1 hboth.2
      have hk₀_0_lt := hlt_of_mid false k₀ (forcingTime B L (idx (m - 1), 0)) h0_k₀ hmid_notB
        hm_2 hm_3 le_rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hk₀_0_lt; omega
    have hcontra_from_bwd : forcingTime B L (idx (m - 1), 0) < forcingTime B L (idx m, 1) →
        forcingTime B L (idx (m - 1), 2) < forcingTime B L (idx m, 1) →
        forcingTime B L (idx (m - 1), 3) < forcingTime B L (idx m, 1) → (k₀, 1) ∉ B → False := by
      intro hm10 hm12 hm13 h1_k₀
      have hind_bwd : ∀ d ≤ m - 2,
          forcingTime B L (idx (m - 1 - d), 1) < forcingTime B L (idx m, 1) ∧
            forcingTime B L (idx (m - 1 - d - 1), 0) < forcingTime B L (idx (m - 1 - d), 1) ∧
            forcingTime B L (idx (m - 1 - d - 1), 2) < forcingTime B L (idx (m - 1 - d), 1) ∧
            forcingTime B L (idx (m - 1 - d - 1), 3) < forcingTime B L (idx (m - 1 - d), 1) := by
        intro d hd; induction d with
        | zero =>
          rw [show m - 1 - 0 = m - 1 by omega]
          have hsb := hstep_bwd (m - 1) (by omega) (by omega)
            (by rwa [show m - 1 + 1 = m by omega]) (by rwa [show m - 1 + 1 = m by omega])
            (by rwa [show m - 1 + 1 = m by omega])
          rwa [show m - 1 + 1 = m by omega] at hsb
        | succ d ih =>
          obtain ⟨h1_lt, h0_lt, h2_lt, h3_lt⟩ := ih (by omega)
          rw [show m - 1 - d - 1 = m - 1 - (d + 1) by omega] at h0_lt h2_lt h3_lt
          have hsb := hstep_bwd (m - 1 - (d + 1)) (by omega) (by omega)
            (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
            (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
            (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
          rw [show m - 1 - (d + 1) + 1 = m - 1 - d by omega] at hsb
          exact ⟨hsb.1.trans h1_lt, hsb.2.1, hsb.2.2.1, hsb.2.2.2⟩
      obtain ⟨h1_lt, h0_0, h0_2, h0_3⟩ := hind_bwd (m - 2) le_rfl
      rw [show m - 1 - (m - 2) = 1 by omega] at h1_lt h0_0 h0_2 h0_3
      rw [show (1 : ℕ) - 1 = 0 by omega, hidx0] at h0_0 h0_2 h0_3; rw [hidxm] at h1_lt
      have hk₀_0_B : (k₀, 0) ∈ B := by
        by_contra h0_notB
        rcases diamondNecklace_zero_forced_from_next hm hL huniv k₀ h0_notB with h10 | ⟨hnext, _⟩
        · omega
        · rw [← hidx0, hidx_next 0, hidx0, zero_add] at hnext; omega
      have hmid_notB : (k₀, 2) ∉ B ∨ (k₀, 3) ∉ B := by
        by_contra hboth; push Not at hboth
        exact hnot_triple 0 2 3 (by decide) (by decide) (by decide) hk₀_0_B hboth.1 hboth.2
      have hk₀_1_lt := hlt_of_mid true k₀ (forcingTime B L (idx 1, 1)) h1_k₀ hmid_notB
        h0_2 h0_3 (by simp only [↓reduceIte]; rw [← hidx0, hidx_next 0])
      simp only [↓reduceIte] at hk₀_1_lt; omega
    have hcontra_bwd_k₀ : (k₀, 1) ∉ B → ((k₀, 0) ∈ B → False) → False := by
      intro h1_k₀ hnot_in
      obtain ⟨u, hadj_u, hlt_u, hun_u⟩ := exists_forcingTime_witness hL huniv h1_k₀
      have hmid_case : ∀ {q : Fin 4}, u = (k₀, q) → (diamondNecklace m).Adj (k₀, q) (k₀, 0) →
          False := by
        rintro q rfl hadjq0
        by_cases h0_in : (k₀, 0) ∈ B
        · exact hnot_in h0_in
        · rcases diamondNecklace_zero_forced_from_next hm hL huniv k₀ h0_in with h10 | hf
          · have h01 := hun_u (k₀, 0) hadjq0 (fun h ↦ by cases h); omega
          · rw [← hidx0, hidx_next 0] at hf
            exact hcontra_from_fwd hf.1
              (hf.2 (idx 1, 2) (hadj_in _ 1 2 (by decide) (by decide))
                (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs))
              (hf.2 (idx 1, 3) (hadj_in _ 1 3 (by decide) (by decide))
                (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)) h0_in
      rcases diamondNecklace_adj_one_cases k₀ u hadj_u with rfl | rfl | ⟨_, hmod, hu2⟩
      · exact hmid_case rfl (hadj_in k₀ 2 0 (by decide) (by decide))
      · exact hmid_case rfl (hadj_in k₀ 3 0 (by decide) (by decide))
      · have hu_eq : u = (idx (m - 1), 0) :=
          Prod.ext (Fin.ext (by dsimp [idx]; rw [hmod_inv u.1 k₀ hmod.symm])) hu2
        subst hu_eq; rw [← hidxm] at hlt_u
        exact hcontra_from_bwd hlt_u
          (hidxm ▸ hun_u (idx (m - 1), 2) (hadj_in _ 0 2 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs))
          (hidxm ▸ hun_u (idx (m - 1), 3) (hadj_in _ 0 3 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)) h1_k₀
    have hcontra_when_0_in : (k₀, 0) ∈ B → False := by
      intro h0_in
      have h1_k₀ : (k₀, 1) ∉ B := hk₀_not_both.resolve_left (not_not.mpr h0_in)
      have hmid_notB : (k₀, 2) ∉ B ∨ (k₀, 3) ∉ B := by
        by_contra hboth; push Not at hboth
        exact hnot_triple 0 2 3 (by decide) (by decide) (by decide) h0_in hboth.1 hboth.2
      obtain ⟨q, hq_mem, hqB⟩ : ∃ q ∈ ({2, 3} : Finset (Fin 4)), (k₀, q) ∉ B := by
        rcases hmid_notB with h2 | h3
        · exact ⟨2, by simp, h2⟩
        · exact ⟨3, by simp, h3⟩
      obtain ⟨u, hadj_u, hlt_u, hun_u⟩ := exists_forcingTime_witness hL huniv h1_k₀
      have hq_lt_1 : forcingTime B L (k₀, q) < forcingTime B L (k₀, 1) := by
        rcases diamondNecklace_adj_one_cases k₀ u hadj_u with rfl | rfl | ⟨_, hmod, hu2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl
          · exact hlt_u
          · exact hun_u (k₀, 3) (hadj_in k₀ 2 3 (by decide) (by decide)) (fun h ↦ by cases h)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl
          · exact hun_u (k₀, 2) (hadj_in k₀ 3 2 (by decide) (by decide)) (fun h ↦ by cases h)
          · exact hlt_u
        · have hu_eq : u = (idx (m - 1), 0) :=
            Prod.ext (Fin.ext (by dsimp [idx]; rw [hmod_inv u.1 k₀ hmod.symm])) hu2
          subst hu_eq; rw [← hidxm] at hlt_u
          exact absurd (hcontra_from_bwd hlt_u
            (hidxm ▸ hun_u (idx (m - 1), 2) (hadj_in _ 0 2 (by decide) (by decide))
              (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs))
            (hidxm ▸ hun_u (idx (m - 1), 3) (hadj_in _ 0 3 (by decide) (by decide))
              (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)) h1_k₀) False.elim
      obtain ⟨w, hadj_w, hlt_w, hun_w⟩ := exists_forcingTime_witness hL huniv hqB
      have hw_eq : w = (k₀, 0) := by
        rcases w with ⟨kw, jw⟩
        rcases hadj_w with ⟨h1, h2, _⟩ | ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
        · have hkw : kw = k₀ := h1; subst kw
          fin_cases jw <;> dsimp only at h2
          · rfl
          · change forcingTime B L (k₀, 1) < forcingTime B L (k₀, q) at hlt_w
            have hτ0 : forcingTime B L (k₀, 0) = 0 := by rw [forcingTime_def]; split_ifs; rfl
            omega
          · have hq3 : q = 3 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
              rcases hq_mem with rfl | rfl
              · exact absurd rfl h2
              · rfl
            subst hq3
            change ∀ u, (diamondNecklace m).Adj (k₀, 2) u → u ≠ (k₀, 3) →
              forcingTime B L u < forcingTime B L (k₀, 3) at hun_w
            have hlt1 := hun_w (k₀, 1) (hadj_in k₀ 2 1 (by decide) (by decide)) (fun h ↦ by cases h)
            omega
          · have hq2 : q = 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
              rcases hq_mem with rfl | rfl
              · rfl
              · exact absurd rfl h2
            subst hq2
            change ∀ u, (diamondNecklace m).Adj (k₀, 3) u → u ≠ (k₀, 2) →
              forcingTime B L u < forcingTime B L (k₀, 2) at hun_w
            have hlt1 := hun_w (k₀, 1) (hadj_in k₀ 3 1 (by decide) (by decide)) (fun h ↦ by cases h)
            omega
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl <;> cases h3
        · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
          rcases hq_mem with rfl | rfl <;> cases h2
      subst hw_eq
      have h11_lt_q := hun_w (idx 1, 1)
        (Or.inr ⟨(hidx_ne 1 le_rfl hm).symm, Or.inl ⟨by simp [idx], rfl, rfl⟩⟩)
        (fun h ↦ (hidx_ne 1 le_rfl hm) (congrArg Prod.fst h))
      obtain ⟨_, h1B_1, _⟩ := hcard1_props (idx 1) (hk₀_unique (idx 1) (hidx_ne 1 le_rfl hm))
      obtain ⟨w₁, hadj_w₁, hlt_w₁, hun_w₁⟩ := exists_forcingTime_witness hL huniv h1B_1
      have h10_lt_11 : forcingTime B L (idx 1, 0) < forcingTime B L (idx 1, 1) := by
        rcases diamondNecklace_adj_one_cases (idx 1) w₁ hadj_w₁ with rfl | rfl | ⟨_, hmod₁, hw₁_2⟩
        · exact hun_w₁ (idx 1, 0) (hadj_in _ 2 0 (by decide) (by decide)) (fun h ↦ by cases h)
        · exact hun_w₁ (idx 1, 0) (hadj_in _ 3 0 (by decide) (by decide)) (fun h ↦ by cases h)
        · have hw₁_eq : w₁ = (k₀, 0) := by
            have hval : w₁.1.val = k₀.val := by
              have hstep := hmod_inv w₁.1 (idx 1) hmod₁.symm
              have hprev1 := congrArg Fin.val (hidx_prev 0); dsimp at hprev1
              rw [hprev1, hidx0] at hstep; exact hstep
            exact Prod.ext (Fin.ext hval) hw₁_2
          subst hw₁_eq
          have hq_lt_11 := hun_w₁ (k₀, q) (hadj_in k₀ 0 q (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
            rcases hq_mem with rfl | rfl <;> decide) (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
            rcases hq_mem with rfl | rfl <;> decide)) (fun h ↦
              (hidx_ne 1 le_rfl hm) (congrArg Prod.fst h).symm)
          omega
      have hind_wave : ∀ r, 1 ≤ r → r ≤ m - 1 →
          forcingTime B L (idx r, 0) < forcingTime B L (idx r, 1) ∧
            forcingTime B L (idx (r + 1), 1) < forcingTime B L (idx r, 0) := by
        intro r hr1 hrm1; induction r with
        | zero => omega
        | succ r ih =>
          rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hr1) with rfl | hr_pos
          · obtain ⟨h0B_1, _, _⟩ := hcard1_props (idx 1) (hk₀_unique (idx 1) (hidx_ne 1 le_rfl hm))
            rcases diamondNecklace_zero_forced_from_next hm hL huniv (idx 1) h0B_1 with h10 | hf1
            · omega
            · rw [hidx_next 1] at hf1; exact ⟨h10_lt_11, hf1.1⟩
          · obtain ⟨h0_lt_1, hnext1⟩ := ih (by omega) (by omega)
            obtain ⟨h0B_r, h1B_r, _⟩ := hcard1_props (idx (r + 1))
              (hk₀_unique (idx (r + 1)) (hidx_ne (r + 1) (by omega) (by omega)))
            have h0_lt_1' :
                forcingTime B L (idx (r + 1), 0) < forcingTime B L (idx (r + 1), 1) := by
              rcases diamondNecklace_one_forced_from_prev hm hL huniv (idx (r + 1)) h1B_r with
                h | ⟨hp, _⟩
              · exact h
              · have hpeq := hidx_prev r; rw [hpeq] at hp; omega
            rcases diamondNecklace_zero_forced_from_next hm hL huniv (idx (r + 1)) h0B_r with
              h | hf1
            · omega
            · rw [hidx_next (r + 1)] at hf1; exact ⟨h0_lt_1', hf1.1⟩
      obtain ⟨hm1_01, hm_10⟩ := hind_wave (m - 1) (by omega) le_rfl
      rw [show m - 1 + 1 = m by omega, hidxm] at hm_10
      have hchain : forcingTime B L (idx (m - 1), 0) < forcingTime B L (k₀, 1) := by
        by_cases hm2 : m = 2
        · subst hm2; rw [show 2 - 1 = 1 by decide] at hm1_01 hm_10; omega
        · have h1_to_m1 : ∀ r, 1 ≤ r → r ≤ m - 1 →
              forcingTime B L (idx r, 1) < forcingTime B L (k₀, 1) := by
            intro r hr1 hrm1; induction r with
            | zero => omega
            | succ r ih =>
              rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hr1) with rfl | hr_pos
              · simpa using (by omega : forcingTime B L (idx 1, 1) < forcingTime B L (k₀, 1))
              · have hprev := ih (by omega) (by omega)
                obtain ⟨h0_lt_1, hnext1⟩ := hind_wave r (by omega) (by omega); omega
          have := h1_to_m1 (m - 1) (by omega) le_rfl; omega
      omega
    by_cases h0_k₀ : (k₀, 0) ∉ B
    · obtain ⟨u₀, hadj_u₀, hlt_u₀, hun_u₀⟩ := exists_forcingTime_witness hL huniv h0_k₀
      have hmid_lt_0 :
          forcingTime B L (k₀, 2) < forcingTime B L (k₀, 0) ∧
            forcingTime B L (k₀, 3) < forcingTime B L (k₀, 0) → False := by
        rintro ⟨h2_lt_0, h3_lt_0⟩
        by_cases h1_k₀ : (k₀, 1) ∉ B
        · exact hcontra_bwd_k₀ h1_k₀ hcontra_when_0_in
        · push Not at h1_k₀
          have hmid_notB : (k₀, 2) ∉ B ∨ (k₀, 3) ∉ B := by
            by_contra hboth; push Not at hboth
            exact hnot_triple 1 2 3 (by decide) (by decide) (by decide) h1_k₀ hboth.1 hboth.2
          obtain ⟨q, hq_mem, hqB⟩ : ∃ q ∈ ({2, 3} : Finset (Fin 4)), (k₀, q) ∉ B := by
            rcases hmid_notB with h2 | h3
            · exact ⟨2, by simp, h2⟩
            · exact ⟨3, by simp, h3⟩
          obtain ⟨w, hadj_w, hlt_w, hun_w⟩ := exists_forcingTime_witness hL huniv hqB
          have hm1_0_lt_q : forcingTime B L (idx (m - 1), 0) < forcingTime B L (k₀, q) := by
            rcases w with ⟨kw, jw⟩
            rcases hadj_w with ⟨h1, h2, _⟩ | ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
            · have hkw : kw = k₀ := h1; subst kw
              fin_cases jw <;> dsimp only at h2
              · change forcingTime B L (k₀, 0) < forcingTime B L (k₀, q) at hlt_w
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                rcases hq_mem with rfl | rfl <;> omega
              · have hprev_eq :
                    (⟨((idx (m - 1)).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ := by
                  have := hidx_next (m - 1); rwa [show m - 1 + 1 = m by omega, hidxm] at this
                change ∀ u, (diamondNecklace m).Adj (k₀, 1) u → u ≠ (k₀, q) →
                  forcingTime B L u < forcingTime B L (k₀, q) at hun_w
                exact hun_w (idx (m - 1), 0)
                  (Or.inr ⟨(hidx_ne (m - 1) (by omega) (by omega)).symm,
                    Or.inr ⟨(congrArg Fin.val hprev_eq).symm, rfl, rfl⟩⟩)
                  (fun h ↦ (hidx_ne (m - 1) (by omega) (by omega)) (congrArg Prod.fst h))
              · have hq3 : q = 3 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                  rcases hq_mem with rfl | rfl
                  · exact absurd rfl h2
                  · rfl
                subst hq3
                change ∀ u, (diamondNecklace m).Adj (k₀, 2) u → u ≠ (k₀, 3) →
                  forcingTime B L u < forcingTime B L (k₀, 3) at hun_w
                have := hun_w (k₀, 0) (hadj_in k₀ 2 0 (by decide) (by decide)) (fun h ↦ by cases h)
                omega
              · have hq2 : q = 2 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                  rcases hq_mem with rfl | rfl
                  · rfl
                  · exact absurd rfl h2
                subst hq2
                change ∀ u, (diamondNecklace m).Adj (k₀, 3) u → u ≠ (k₀, 2) →
                  forcingTime B L u < forcingTime B L (k₀, 2) at hun_w
                have := hun_w (k₀, 0) (hadj_in k₀ 3 0 (by decide) (by decide)) (fun h ↦ by cases h)
                omega
            · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
              rcases hq_mem with rfl | rfl <;> cases h3
            · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
              rcases hq_mem with rfl | rfl <;> cases h2
          have hm1_0_lt_0 : forcingTime B L (idx (m - 1), 0) < forcingTime B L (k₀, 0) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
            rcases hq_mem with rfl | rfl <;> omega
          obtain ⟨h0B_m1, h1B_m1, hmidB_m1⟩ := hcard1_props (idx (m - 1))
            (hk₀_unique (idx (m - 1)) (hidx_ne (m - 1) (by omega) (by omega)))
          have hm1_1_lt_0 :
              forcingTime B L (idx (m - 1), 1) < forcingTime B L (idx (m - 1), 0) := by
            rcases diamondNecklace_zero_forced_from_next hm hL huniv (idx (m - 1)) h0B_m1 with
              h10 | ⟨_, hun_next⟩
            · exact h10
            · have hnext_eq :
                  (⟨((idx (m - 1)).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ := by
                have := hidx_next (m - 1); rwa [show m - 1 + 1 = m by omega, hidxm] at this
              rw [hnext_eq] at hun_next
              have hq_lt := hun_next (k₀, q) (hadj_in k₀ 1 q (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                rcases hq_mem with rfl | rfl <;> decide) (by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
                rcases hq_mem with rfl | rfl <;> decide)) (fun h ↦
                  (hidx_ne (m - 1) (by omega) (by omega)) (congrArg Prod.fst h).symm)
              omega
          have hm1_step :
              forcingTime B L (idx (m - 1), 1) < forcingTime B L (k₀, 0) ∧
                forcingTime B L (idx (m - 1 - 1), 0) < forcingTime B L (idx (m - 1), 1) ∧
                forcingTime B L (idx (m - 1 - 1), 2) < forcingTime B L (idx (m - 1), 1) ∧
                forcingTime B L (idx (m - 1 - 1), 3) < forcingTime B L (idx (m - 1), 1) := by
            rcases diamondNecklace_one_forced_from_prev hm hL huniv (idx (m - 1)) h1B_m1 with
              h01 | hf
            · omega
            · have hp : (⟨((idx (m - 1)).val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                  idx (m - 1 - 1) := by
                have := hidx_prev (m - 1 - 1); rwa [show m - 1 - 1 + 1 = m - 1 by omega] at this
              rw [hp] at hf
              exact ⟨hm1_1_lt_0.trans hm1_0_lt_0, hf.1,
                hf.2 (idx (m - 1 - 1), 2) (hadj_in _ 0 2 (by decide) (by decide))
                  (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs),
                hf.2 (idx (m - 1 - 1), 3) (hadj_in _ 0 3 (by decide) (by decide))
                  (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)⟩
          have hind_bwd0 : ∀ d ≤ m - 2,
              forcingTime B L (idx (m - 1 - d), 1) < forcingTime B L (k₀, 0) ∧
                forcingTime B L (idx (m - 1 - d - 1), 0) < forcingTime B L (idx (m - 1 - d), 1) ∧
                forcingTime B L (idx (m - 1 - d - 1), 2) < forcingTime B L (idx (m - 1 - d), 1) ∧
                forcingTime B L (idx (m - 1 - d - 1), 3) <
                  forcingTime B L (idx (m - 1 - d), 1) := by
            intro d hd; induction d with
            | zero =>
              rw [show m - 1 - 0 = m - 1 by omega]; exact hm1_step
            | succ d ih =>
              obtain ⟨h1_lt, h0_lt, h2_lt, h3_lt⟩ := ih (by omega)
              rw [show m - 1 - d - 1 = m - 1 - (d + 1) by omega] at h0_lt h2_lt h3_lt
              have hsb := hstep_bwd (m - 1 - (d + 1)) (by omega) (by omega)
                (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
                (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
                (by rwa [show m - 1 - (d + 1) + 1 = m - 1 - d by omega])
              rw [show m - 1 - (d + 1) + 1 = m - 1 - d by omega] at hsb
              exact ⟨hsb.1.trans h1_lt, hsb.2.1, hsb.2.2.1, hsb.2.2.2⟩
          obtain ⟨h1_lt, h0_0, _, _⟩ := hind_bwd0 (m - 2) le_rfl
          rw [show m - 1 - (m - 2) = 1 by omega] at h1_lt h0_0
          rw [show (1 : ℕ) - 1 = 0 by omega, hidx0] at h0_0
          omega
      rcases diamondNecklace_adj_zero_cases k₀ u₀ hadj_u₀ with rfl | rfl | ⟨_, hmod, hu2⟩
      · exact hmid_lt_0 ⟨hlt_u₀,
          hun_u₀ (k₀, 3) (hadj_in k₀ 2 3 (by decide) (by decide)) (fun h ↦ by cases h)⟩
      · exact hmid_lt_0 ⟨
          hun_u₀ (k₀, 2) (hadj_in k₀ 3 2 (by decide) (by decide)) (fun h ↦ by cases h), hlt_u₀⟩
      · have hu_eq : u₀ = (idx 1, 1) := Prod.ext (Fin.ext (by dsimp [idx]; rw [← hmod])) hu2
        subst hu_eq; rw [← hidx0] at hlt_u₀ hun_u₀
        exact hcontra_from_fwd hlt_u₀
          (hun_u₀ (idx 1, 2) (hadj_in _ 1 2 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs))
          (hun_u₀ (idx 1, 3) (hadj_in _ 1 3 (by decide) (by decide))
            (fun h ↦ by have hs := congrArg Prod.snd h; dsimp at hs; cases hs)) h0_k₀
    · push Not at h0_k₀; exact hcontra_when_0_in h0_k₀

/-- For every `m ≥ 2`, the diamond necklace `diamondNecklace m` ($N_m$) has independence number
`3 * m / 2` ($\lfloor \frac{3}{8}(4m) \rfloor$). -/
theorem diamondNecklace_indepNum {m : ℕ} (hm : 2 ≤ m) :
    (diamondNecklace m).indepNum = 3 * m / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (diamondNecklace m).exists_isNIndepSet_indepNum; rw [← hI.card_eq]
    let fib (k : Fin m) : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ (k, j) ∈ I
    have hI_sum : I.card = ∑ k : Fin m, (fib k).card := by
      have hfin : I = Finset.univ.filter fun x : Fin m × Fin 4 ↦ x.2 ∈ fib x.1 := by
        ext ⟨k, j⟩; simp [fib]
      rw [hfin, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
    have hadj_mid : ∀ (k : Fin m) {j j' : Fin 4}, j ∉ ({0, 1} : Finset (Fin 4)) → j' ≠ j →
        (diamondNecklace m).Adj (k, j) (k, j') := by
      intro k j j' hj01 hjj'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj01
      refine Or.inl ⟨rfl, hjj'.symm, ?_⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> dsimp at h
      · exact hj01.1 h
      · exact hj01.2 h
    have hfib_le2 : ∀ k : Fin m, (fib k).card ≤ 2 := by
      intro k; by_contra hgt; have h3 : 3 ≤ (fib k).card := by omega
      have hnot_sub : ¬ (fib k ⊆ ({0, 1} : Finset (Fin 4))) := fun hsub ↦ by
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨j, hj, hj01⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨j', hj', hjj'⟩ := Finset.exists_mem_ne (s := fib k) (by omega) j
      exact hI.isIndepSet (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2
        (fun h ↦ hjj' (congrArg Prod.snd h).symm) (hadj_mid k hj01 hjj')
    have hfib_eq2 : ∀ k : Fin m, (fib k).card = 2 → (k, 0) ∈ I ∧ (k, 1) ∈ I := by
      intro k hk2
      have hsub : fib k ⊆ ({0, 1} : Finset (Fin 4)) := by
        intro j hj; by_contra hj01
        obtain ⟨j', hj', hjj'⟩ := Finset.exists_mem_ne (s := fib k) (by omega) j
        exact hI.isIndepSet (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj').2
          (fun h ↦ hjj' (congrArg Prod.snd h).symm) (hadj_mid k hj01 hjj')
      have heq : fib k = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by simp [hk2])
      exact ⟨(Finset.mem_filter.mp (by simp [heq] : (0 : Fin 4) ∈ fib k)).2,
        (Finset.mem_filter.mp (by simp [heq] : (1 : Fin 4) ∈ fib k)).2⟩
    let next (k : Fin m) : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hpair_le3 : ∀ k : Fin m, (fib k).card + (fib (next k)).card ≤ 3 := by
      intro k; have hc1 := hfib_le2 k; have hc2 := hfib_le2 (next k); by_contra hgt
      have hk0 := (hfib_eq2 k (by omega)).1; have hnext1 := (hfib_eq2 (next k) (by omega)).2
      have hne : k ≠ next k := fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp [next] at hval
        by_cases hk1 : k.val + 1 < m
        · rw [Nat.mod_eq_of_lt hk1] at hval; omega
        · rw [show k.val + 1 = m by omega, Nat.mod_self] at hval; omega
      exact hI.isIndepSet hk0 hnext1 (fun h ↦ hne (congrArg Prod.fst h))
        (Or.inr ⟨hne, Or.inl ⟨rfl, rfl, rfl⟩⟩)
    have hsum_pair : ∑ k : Fin m, ((fib k).card + (fib (next k)).card) ≤ 3 * m :=
      (Finset.sum_le_sum fun k _ ↦ hpair_le3 k).trans (by simp [mul_comm])
    have hnext_bij : ∑ k : Fin m, (fib (next k)).card = ∑ k : Fin m, (fib k).card := by
      refine Finset.sum_bij (fun k _ ↦ next k) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ ?_) (fun b _ ↦ ?_) (fun _ _ ↦ rfl)
      · have hval := congrArg Fin.val hab; dsimp [next] at hval
        have hstep : (a.val + 1 + (m - 1)) % m = (b.val + 1 + (m - 1)) % m := by
          rw [Nat.add_mod (a.val + 1), hval, ← Nat.add_mod]
        rw [show a.val + 1 + (m - 1) = a.val + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.isLt, show b.val + 1 + (m - 1) = b.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt] at hstep; exact Fin.ext hstep
      · refine ⟨⟨(b.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [next]; rw [Nat.mod_add_mod, show b.val + (m - 1) + 1 = b.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
    rw [Finset.sum_add_distrib, hnext_bij, ← two_mul, ← hI_sum] at hsum_pair; omega
  · let fibI (k : Fin m) : Finset (Fin 4) :=
      if k.val % 2 = 0 ∧ k.val + 1 < m then {0, 1} else {2}
    let I : Finset (Fin m × Fin 4) := Finset.univ.filter fun x : Fin m × Fin 4 ↦ x.2 ∈ fibI x.1
    have hind : (diamondNecklace m).IsIndepSet (I : Set (Fin m × Fin 4)) := by
      intro u hu v hv _ hadj
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      rcases hadj with ⟨h1, h2, h3⟩ | ⟨_, ⟨hmod, hu2, hv2⟩ | ⟨hmod, hv2, hu2⟩⟩
      · rw [← h1] at hv; dsimp only [fibI] at hu hv; split_ifs at hu hv
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
          · exact h2 (hu0.trans hv0.symm)
          · exact h3 (Or.inl ⟨hu0, hv1⟩)
          · exact h3 (Or.inr ⟨hu1, hv0⟩)
          · exact h2 (hu1.trans hv1.symm)
        · simp only [Finset.mem_singleton] at hu hv; exact h2 (hu.trans hv.symm)
      · dsimp only [fibI] at hu hv
        split_ifs at hu with hku <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        · split_ifs at hv with hkv <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          · have := Nat.mod_eq_of_lt hku.2; omega
          · rw [hv2] at hv; cases hv
        · rw [hu2] at hu; cases hu
      · dsimp only [fibI] at hu hv
        split_ifs at hv with hkv <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        · split_ifs at hu with hku <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          · have := Nat.mod_eq_of_lt hkv.2; omega
          · rw [hu2] at hu; cases hu
        · rw [hv2] at hv; cases hv
    have hcard : I.card = 3 * m / 2 := by
      have hsplit : I.card = ∑ k : Fin m, (fibI k).card := by
        simp only [I, Finset.card_filter]; rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hsplit]
      have hterm : ∀ k : Fin m, (fibI k).card =
          1 + if k.val % 2 = 0 ∧ k.val + 1 < m then 1 else 0 := fun k ↦ by
        dsimp only [fibI]; split_ifs <;> decide
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
      have hcount : (Finset.univ.filter fun k : Fin m ↦ k.val % 2 = 0 ∧ k.val + 1 < m).card =
          m / 2 :=
        (Finset.card_bij (t := Finset.range (m / 2)) (fun k _ ↦ k.val / 2)
          (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
          (fun a ha b hb hab ↦ Fin.ext (by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
          (fun q hq ↦ by
            have := Finset.mem_range.mp hq
            exact ⟨⟨2 * q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
              by dsimp; omega⟩, by dsimp; omega⟩)).trans (Finset.card_range (m / 2))
      rw [hcount]; omega
    exact hcard ▸ hind.card_le_indepNum

end DiamondNecklaceInvariants

end Papers.arxiv_2607_12890
