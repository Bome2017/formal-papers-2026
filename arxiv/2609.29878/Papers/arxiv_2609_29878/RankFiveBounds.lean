module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.DavenportRankTwo
public import Papers.arxiv_2609_29878.Conjectures

import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Rank $\ge 5$ Family, Least Unbounded Rank, and Scale Lower Bounds (`arXiv:2609.29878`)

Formalizes the rank $\ge 5$ family $F_{m,r} = C_m^{r-4} \oplus C_{3m}^3 \oplus C_{6m}$
(`\label{thm:rank-five}`), the least-rank threshold $3 \le r_0 \le 5$ (`\label{prob:least-rank}`,
`\label{prop:least-rank}`), the negative resolution of the rank-bound and Liu problems
(`\label{cor:main}`, `\label{prob:liu}`), and the $\frac{\lfloor r/5 \rfloor}{6}\exp(G)$ and
$\frac{1}{54}r(G)\exp(G)$ lower-bound families $H_{m,r}$ (`\label{prop:rank-exponent-lower}`) from
Sections 3.2 and 6 of Guoqing Wang,
*Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`).

## Main declarations

- `Papers.«arxiv-2609.29878».WangGroupF`,
  `Papers.«arxiv-2609.29878».invariantFactors_wangGroupF`,
  `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_wangGroupF`,
  `Papers.«arxiv-2609.29878».rank_wangGroupF`,
  `Papers.«arxiv-2609.29878».davenportExcess_wangGroupF` (`\label{thm:rank-five}`).
- `Papers.«arxiv-2609.29878».HasUnboundedDavenportExcessAtRank`,
  `Papers.«arxiv-2609.29878».leastUnboundedExcessRank`,
  `Papers.«arxiv-2609.29878».exists_leastUnboundedExcessRank`,
  `Papers.«arxiv-2609.29878».three_le_leastUnboundedExcessRank`,
  `Papers.«arxiv-2609.29878».leastUnboundedExcessRank_le_five`,
  `Papers.«arxiv-2609.29878».unbounded_davenportExcess_of_ge_leastUnboundedExcessRank`
  (`\label{prob:least-rank}`, `\label{prop:least-rank}`).
- `Papers.«arxiv-2609.29878».unbounded_davenportExcess_of_rank_ge_five`,
  `Papers.«arxiv-2609.29878».not_rankBoundProblem`,
  `Papers.«arxiv-2609.29878».not_linearRankBoundProblem`,
  `Papers.«arxiv-2609.29878».unbounded_davenportExcess_div_rank_five`,
  `Papers.«arxiv-2609.29878».not_hasFiniteLiuSupremum`,
  `Papers.«arxiv-2609.29878».liuSupremum_eq_top`,
  `Papers.«arxiv-2609.29878».rankDavenportExcessSupremum_eq_top`,
  `Papers.«arxiv-2609.29878».rankFiveLiuSupremum_eq_top` (`\label{cor:main}`, `\label{prob:liu}`).
- `Papers.«arxiv-2609.29878».WangGroupH`,
  `Papers.«arxiv-2609.29878».invariantFactors_wangGroupH`,
  `Papers.«arxiv-2609.29878».rank_wangGroupH`,
  `Papers.«arxiv-2609.29878».exponent_wangGroupH`,
  `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_wangGroupH`,
  `Papers.«arxiv-2609.29878».davenportExcess_wangGroupH`,
  `Papers.«arxiv-2609.29878».exists_infinite_rank_exponent_lower_bound`,
  `Papers.«arxiv-2609.29878».exists_infinite_rank_exponent_div_54_lower_bound`
  (`\label{prop:rank-exponent-lower}` & remark).

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- `\label{thm:rank-five}` (`lines 805–961`): `WangGroupF`, `invariantFactors_wangGroupF`,
  `invariantFactorDavenportBound_wangGroupF`, `rank_wangGroupF`, `davenportExcess_wangGroupF`.
- `\label{prob:least-rank}` & `\label{prop:least-rank}` (`lines 972–1002`):
  `HasUnboundedDavenportExcessAtRank`, `leastUnboundedExcessRank`,
  `exists_leastUnboundedExcessRank`, `three_le_leastUnboundedExcessRank`,
  `leastUnboundedExcessRank_le_five`, `unbounded_davenportExcess_of_ge_leastUnboundedExcessRank`.
- `\label{prob:liu}` & `\label{cor:main}` (`lines 1214–1239`):
  `unbounded_davenportExcess_of_rank_ge_five`, `not_rankBoundProblem`,
  `not_linearRankBoundProblem`, `unbounded_davenportExcess_div_rank_five`,
  `not_hasFiniteLiuSupremum`, `liuSupremum_eq_top`,
  `rankDavenportExcessSupremum_eq_top`, `rankFiveLiuSupremum_eq_top`.
- `\label{prop:rank-exponent-lower}` & remark (`lines 1242–1285`): `WangGroupH`,
  `invariantFactors_wangGroupH`, `rank_wangGroupH`, `exponent_wangGroupH`,
  `invariantFactorDavenportBound_wangGroupH`, `davenportExcess_wangGroupH`,
  `exists_infinite_rank_exponent_lower_bound`,
  `exists_infinite_rank_exponent_div_54_lower_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Explicit rank $\ge 5$ family $F_{m,r}$ (`\label{thm:rank-five}`) -/

/-- The finite abelian group $F_{m,r} = (\mathbb{Z}/m\mathbb{Z})^{r-4} \times
(\mathbb{Z}/3m\mathbb{Z})^3 \times (\mathbb{Z}/6m\mathbb{Z})$ (`\label{thm:rank-five}`). -/
abbrev WangGroupF (m r : ℕ) : Type :=
  (Fin (r - 4) → ZMod m) × (Fin 3 → ZMod (3 * m)) × ZMod (6 * m)

private abbrev wangGroupF5 (m : ℕ) : Type :=
  ZMod m × (Fin 3 → ZMod (3 * m)) × ZMod (6 * m)

private def wangGroupFChainEquiv (m r : ℕ) :
    WangGroupF m r ≃+
      ∀ i : Fin ((if m = 1 then [] else List.replicate (r - 4) m) ++
        (List.replicate 3 (3 * m) ++ [6 * m])).length,
        ZMod ((if m = 1 then [] else List.replicate (r - 4) m) ++
          (List.replicate 3 (3 * m) ++ [6 * m]))[i] := by
  let e1 : ZMod (6 * m) ≃+ (Fin 1 → ZMod (6 * m)) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], map_add' := fun _ _ ↦ rfl }
  let eTail : (Fin 3 → ZMod (3 * m)) × ZMod (6 * m) ≃+
      ∀ i : Fin (List.replicate 3 (3 * m) ++ [6 * m]).length,
        ZMod (List.replicate 3 (3 * m) ++ [6 * m])[i] :=
    ((piReplicateZModEquiv (k := 3) (m := 3 * m)).prodCongr
      (e1.trans (piReplicateZModEquiv (k := 1) (m := 6 * m)))).trans piAppendAddEquiv
  by_cases hm1 : m = 1
  · subst hm1
    have : Subsingleton (Fin (r - 4) → ZMod 1) := inferInstance
    exact (prodSubsingletonLeftAddEquiv.trans eTail).trans (piCastListEquiv (by simp))
  · exact (((piReplicateZModEquiv (k := r - 4) (m := m)).prodCongr eTail).trans
      piAppendAddEquiv).trans (piCastListEquiv (by simp [hm1]))

private lemma isInvariantFactorChain_wangGroupF {m r : ℕ} (hm : 1 ≤ m) :
    IsInvariantFactorChain ((if m = 1 then [] else List.replicate (r - 4) m) ++
      (List.replicate 3 (3 * m) ++ [6 * m])) := by
  have hm3 : 1 < 3 * m := by omega
  have hm6 : 1 < 6 * m := by omega
  have htail : IsInvariantFactorChain (List.replicate 3 (3 * m) ++ [6 * m]) := by
    apply isInvariantFactorChain_replicate_append hm3
    · exact isInvariantFactorChain_singleton_iff.mpr hm6
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨2, by ring⟩
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte, List.nil_append]; exact htail
  · simp only [hm1, ↓reduceIte]
    refine isInvariantFactorChain_replicate_append (by omega : 1 < m) htail ?_ (r - 4)
    intro x hx
    rcases List.mem_append.mp hx with hx' | hx'
    · rw [(List.mem_replicate.mp hx').2]; exact ⟨3, by ring⟩
    · simp only [List.mem_singleton] at hx'; subst hx'; exact ⟨6, by ring⟩

/-- Canonical invariant factors of `WangGroupF m r` for $m \ge 1$. -/
theorem invariantFactors_wangGroupF {m r : ℕ} [NeZero m] (hm : 1 ≤ m) :
    invariantFactors (WangGroupF m r) =
      (if m = 1 then [] else List.replicate (r - 4) m) ++
        (List.replicate 3 (3 * m) ++ [6 * m]) := by
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  exact invariantFactors_of_list_equiv (isInvariantFactorChain_wangGroupF hm)
    (wangGroupFChainEquiv m r)

/-- Exact evaluation $D^*(F_{m,r}) = (r + 11)m - r + 1$ for $r \ge 4$ and $m \ge 1$. -/
theorem invariantFactorDavenportBound_wangGroupF {m r : ℕ} [NeZero m] (hr : 4 ≤ r) (hm : 1 ≤ m) :
    invariantFactorDavenportBound (WangGroupF m r) = (r + 11) * m - r + 1 := by
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  rw [invariantFactorDavenportBound_def, invariantFactors_wangGroupF hm]
  by_cases hm1 : m = 1
  · subst hm1
    simp only [↓reduceIte, List.nil_append, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.map_singleton, List.sum_singleton]
    omega
  · simp only [hm1, ↓reduceIte, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.map_singleton, List.sum_singleton]
    have h1 : (r - 4) * (m - 1) + 3 * (3 * m - 1) + (6 * m - 1) = (r + 11) * m - r := by
      have h1a : r - 4 ≤ (r - 4) * m := Nat.le_mul_of_pos_right (r - 4) hm
      have h2a : r ≤ (r + 11) * m := by
        have : r ≤ (r + 11) * 1 := by omega
        exact this.trans (Nat.mul_le_mul_left (r + 11) hm)
      have hm3 : 1 ≤ 3 * m := by omega
      have hm6 : 1 ≤ 6 * m := by omega
      zify [hr, hm, hm3, hm6, h1a, h2a]
      ring
    omega

/-- For $r \ge 4$ and $m \ge 2$, `AddGroup.rank (WangGroupF m r) = r`. -/
theorem rank_wangGroupF {m r : ℕ} [NeZero m] (hr : 4 ≤ r) (hm : 2 ≤ m) :
    AddGroup.rank (WangGroupF m r) = r := by
  have hm1 : 1 ≤ m := by omega
  have hmne : m ≠ 1 := by omega
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  rw [rank_eq_length_invariantFactors, invariantFactors_wangGroupF hm1]
  simp [hmne]
  omega

private lemma rank_five_reduced_system_trivial :
    ∀ a1 : Fin 3, ∀ a2 : Fin 3, ∀ a3 : Fin 3, ∀ a4 : Fin 2, ∀ a5 : Fin 2,
      ∀ a6 : Fin 3, ∀ a7 : Fin 3,
      (a1.1 + a2.1 + a6.1) % 3 = 0 →
      (2 * a1.1 + a3.1 + a6.1) % 3 = 0 →
      (a1.1 + a4.1 + a6.1 + a7.1) % 3 = 0 →
      (5 * a1.1 + a2.1 + a3.1 + a5.1 + 3 * a6.1 + a7.1) % 6 = 0 →
      a1.1 = 0 ∧ a2.1 = 0 ∧ a3.1 = 0 ∧ a4.1 = 0 ∧ a5.1 = 0 ∧ a6.1 = 0 ∧ a7.1 = 0 := by
  intro a1 a2 a3 a4 a5 a6 a7
  fin_cases a1 <;> fin_cases a4 <;> fin_cases a5 <;> fin_cases a2 <;>
    fin_cases a3 <;> fin_cases a6 <;> fin_cases a7 <;> decide

private def wangGroupF5Elem (m : ℕ) :
    Fin 7 → wangGroupF5 m :=
  ![(1, ![1, 2, 1], 5),
    (0, ![1, 0, 0], 1),
    (0, ![0, 1, 0], 1),
    (0, ![0, 0, 1], 0),
    (0, ![0, 0, 0], 1),
    (0, ![1, 1, 1], 3),
    (0, ![0, 0, 1], 1)]

private lemma exists_isZeroSumFree_wangGroupF5 (m : ℕ) (hm : 1 ≤ m) :
    ∃ s : Fin (17 * m - 5) → wangGroupF5 m, IsZeroSumFree s := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  let g := wangGroupF5Elem m
  let mult : Fin 7 → ℕ := ![3 * m - 1, 3 * m - 1, 3 * m - 1, 2 * m - 1, 2 * m - 1, 2 * m, 2 * m]
  have hsum_mult : ∑ i : Fin 7, mult i = 17 * m - 5 := by
    rw [Fin.sum_univ_seven]
    change (3 * m - 1) + (3 * m - 1) + (3 * m - 1) + (2 * m - 1) + (2 * m - 1) +
      2 * m + 2 * m = 17 * m - 5
    omega
  let sigType := Σ i : Fin 7, Fin (mult i)
  have hcard_sig : Fintype.card sigType = 17 * m - 5 := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum_mult
  let sigEquiv : Fin (17 * m - 5) ≃ sigType := (Fintype.equivFinOfCardEq hcard_sig).symm
  let S₀ : Fin (17 * m - 5) → wangGroupF5 m := fun idx ↦ g (sigEquiv idx).1
  refine ⟨S₀, ?_⟩
  rw [isZeroSumFree_iff]
  intro V hVne hVsum
  let V' : Finset sigType := V.map sigEquiv.toEmbedding
  let c : Fin 7 → ℕ :=
    fun i ↦ (Finset.univ.filter fun x : Fin (mult i) ↦ (⟨i, x⟩ : sigType) ∈ V').card
  have hc_le : ∀ i : Fin 7, c i ≤ mult i := fun i ↦ by
    calc c i ≤ Fintype.card (Fin (mult i)) := Finset.card_le_univ _
      _ = mult i := Fintype.card_fin _
  have hc_card : ∀ i : Fin 7, (V'.filter fun p ↦ p.1 = i).card = c i := fun i ↦ by
    let emb : Fin (mult i) ↪ sigType :=
      ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have himg : (Finset.univ.filter fun x : Fin (mult i) ↦ (⟨i, x⟩ : sigType) ∈ V').map emb =
        V'.filter fun p ↦ p.1 = i := by
      ext ⟨j, x⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨x', hx', hmk⟩
        rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, hx_eq⟩
        cases eq_of_heq hx_eq
        exact ⟨hx', rfl⟩
      · rintro ⟨hmem, rfl⟩
        exact ⟨x, hmem, rfl⟩
    rw [← himg, Finset.card_map]
  have hsum_g : ∑ i : Fin 7, c i • g i = 0 := by
    have hmap : ∑ idx ∈ V, S₀ idx = ∑ p ∈ V', g p.1 := by simp [V', S₀, Finset.sum_map]
    have hV'0 : ∑ p ∈ V', g p.1 = 0 := hmap.symm.trans hVsum
    have hfib : (∑ i : Fin 7, ∑ p ∈ V' with p.1 = i, g p.1) = ∑ p ∈ V', g p.1 :=
      Finset.sum_fiberwise_of_maps_to (s := V') (t := Finset.univ) (g := Sigma.fst)
        (fun _ _ ↦ Finset.mem_univ _) (fun p : sigType ↦ g p.1)
    rw [← hV'0, ← hfib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc c i • g i
        = ∑ _ ∈ V'.filter (fun p : sigType ↦ p.1 = i), g i := by
            rw [← hc_card i, Finset.sum_const]
      _ = ∑ p ∈ V'.filter (fun p : sigType ↦ p.1 = i), g p.1 :=
            Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hcoord1 : m ∣ c 0 := by
    have h : (∑ i : Fin 7, c i • g i).1 = 0 := by rw [hsum_g]; rfl
    rw [Prod.fst_sum, Fin.sum_univ_seven] at h
    have h' : (c 0 : ZMod m) = 0 := by
      simpa [g, wangGroupF5Elem, nsmul_eq_mul] using h
    exact (ZMod.natCast_eq_zero_iff _ m).mp h'
  have hcoord2 : 3 * m ∣ c 0 + c 1 + c 5 := by
    have h : (∑ i : Fin 7, c i • g i).2.1 0 = 0 := by rw [hsum_g]; rfl
    rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_seven] at h
    have h' : (c 0 : ZMod (3 * m)) + ↑(c 1) + ↑(c 5) = 0 := by
      simpa [g, wangGroupF5Elem, nsmul_eq_mul, add_assoc] using h
    have hcast : ((c 0 + c 1 + c 5 : ℕ) : ZMod (3 * m)) = 0 := by push_cast; exact h'
    exact (ZMod.natCast_eq_zero_iff _ (3 * m)).mp hcast
  have hcoord3 : 3 * m ∣ 2 * c 0 + c 2 + c 5 := by
    have h : (∑ i : Fin 7, c i • g i).2.1 1 = 0 := by rw [hsum_g]; rfl
    rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_seven] at h
    have h' : (c 0 : ZMod (3 * m)) * 2 + ↑(c 2) + ↑(c 5) = 0 := by
      simpa [g, wangGroupF5Elem, nsmul_eq_mul, add_assoc] using h
    have hcast : ((2 * c 0 + c 2 + c 5 : ℕ) : ZMod (3 * m)) = 0 := by
      push_cast
      calc 2 * (c 0 : ZMod (3 * m)) + ↑(c 2) + ↑(c 5)
          = ↑(c 0) * 2 + ↑(c 2) + ↑(c 5) := by ring
        _ = 0 := h'
    exact (ZMod.natCast_eq_zero_iff _ (3 * m)).mp hcast
  have hcoord4 : 3 * m ∣ c 0 + c 3 + c 5 + c 6 := by
    have h : (∑ i : Fin 7, c i • g i).2.1 2 = 0 := by rw [hsum_g]; rfl
    rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Fin.sum_univ_seven] at h
    have h' : (c 0 : ZMod (3 * m)) + ↑(c 3) + ↑(c 5) + ↑(c 6) = 0 := by
      simpa [g, wangGroupF5Elem, nsmul_eq_mul, add_assoc] using h
    have hcast : ((c 0 + c 3 + c 5 + c 6 : ℕ) : ZMod (3 * m)) = 0 := by push_cast; exact h'
    exact (ZMod.natCast_eq_zero_iff _ (3 * m)).mp hcast
  have hcoord5 : 6 * m ∣ 5 * c 0 + c 1 + c 2 + c 4 + 3 * c 5 + c 6 := by
    have h : (∑ i : Fin 7, c i • g i).2.2 = 0 := by rw [hsum_g]; rfl
    rw [Prod.snd_sum, Prod.snd_sum, Fin.sum_univ_seven] at h
    have h' : (c 0 : ZMod (6 * m)) * 5 + ↑(c 1) + ↑(c 2) + ↑(c 4) + ↑(c 5) * 3 + ↑(c 6) = 0 := by
      simpa [g, wangGroupF5Elem, nsmul_eq_mul, add_assoc] using h
    have hcast : ((5 * c 0 + c 1 + c 2 + c 4 + 3 * c 5 + c 6 : ℕ) : ZMod (6 * m)) = 0 := by
      push_cast
      calc 5 * (c 0 : ZMod (6 * m)) + ↑(c 1) + ↑(c 2) + ↑(c 4) + 3 * ↑(c 5) + ↑(c 6)
          = ↑(c 0) * 5 + ↑(c 1) + ↑(c 2) + ↑(c 4) + ↑(c 5) * 3 + ↑(c 6) := by ring
        _ = 0 := h'
    exact (ZMod.natCast_eq_zero_iff _ (6 * m)).mp hcast
  have hm_c16 : m ∣ c 1 + c 5 := by
    have h : m ∣ c 0 + (c 1 + c 5) := by
      simpa [add_assoc] using dvd_trans ⟨3, by ring⟩ hcoord2
    exact (Nat.dvd_add_right hcoord1).mp h
  have hm_c26 : m ∣ c 2 + c 5 := by
    have h : m ∣ 2 * c 0 + (c 2 + c 5) := by
      simpa [add_assoc] using dvd_trans ⟨3, by ring⟩ hcoord3
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hcoord1 2)).mp h
  have hm_c367 : m ∣ c 3 + c 5 + c 6 := by
    have h : m ∣ c 0 + (c 3 + c 5 + c 6) := by
      simpa [add_assoc] using dvd_trans ⟨3, by ring⟩ hcoord4
    exact (Nat.dvd_add_right hcoord1).mp h
  have hm_c467 : m ∣ c 4 + c 5 + c 6 := by
    have htot : m ∣ 5 * c 0 + c 1 + c 2 + c 4 + 3 * c 5 + c 6 :=
      dvd_trans ⟨6, by ring⟩ hcoord5
    have hrew : 5 * c 0 + c 1 + c 2 + c 4 + 3 * c 5 + c 6 =
        (5 * c 0 + (c 1 + c 5) + (c 2 + c 5)) + (c 4 + c 5 + c 6) := by ring
    rw [hrew] at htot
    have hleft : m ∣ 5 * c 0 + (c 1 + c 5) + (c 2 + c 5) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_right hcoord1 5) hm_c16) hm_c26
    exact (Nat.dvd_add_right hleft).mp htot
  let a1 : ℕ := c 0 / m
  let a2 : ℕ := c 1 / m
  let a3 : ℕ := c 2 / m
  let a4 : ℕ := c 3 / m
  let a5 : ℕ := c 4 / m
  let a6 : ℕ := (c 5 + m - 1) / m
  let a7 : ℕ := (c 5 + c 6 + m - 1) / m - a6
  have floor_add_ceil : ∀ x y : ℕ, m ∣ x + y → x / m + (y + m - 1) / m = (x + y) / m := by
    intro x y hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hdiv_x := Nat.div_add_mod x m
    set rx := x % m
    have hrx_lt : rx < m := Nat.mod_lt x hm
    by_cases hrx0 : rx = 0
    · have hx : x = m * (x / m) := by omega
      have hle : x / m ≤ q := by
        have : m * (x / m) ≤ m * q := by omega
        exact Nat.le_of_mul_le_mul_left this hm
      have hy : y = m * (q - x / m) := by zify [hle]; linarith
      have hceil : (y + m - 1) / m = q - x / m := by
        have hrew : y + m - 1 = m * (q - x / m) + (m - 1) := by rw [hy]; omega
        rw [hrew, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
      have htot : (x + y) / m = q := by rw [hq, mul_comm, Nat.mul_div_cancel _ hm]
      omega
    · have hlt_q : x / m < q := by
        by_contra! hge
        have : m * q ≤ m * (x / m) := Nat.mul_le_mul_left m hge
        omega
      have hq1 : x / m + 1 ≤ q := Nat.succ_le_of_lt hlt_q
      have hsub1 : 1 ≤ q := le_trans (Nat.le_add_left 1 _) hq1
      have hsub2 : x / m ≤ q - 1 := Nat.le_sub_one_of_lt hlt_q
      have hy : y = m * (q - 1 - x / m) + (m - rx) := by
        zify [hsub1, hsub2, show rx ≤ m by omega]
        linarith
      have hceil : (y + m - 1) / m = q - x / m := by
        have hy' : y + m - 1 = m * (q - x / m) + (m - 1 - rx) := by
          rw [hy]
          have hq_step : q - x / m = (q - 1 - x / m) + 1 := by omega
          rw [hq_step, mul_add, mul_one]
          omega
        rw [hy', Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 - rx < m), add_zero]
      have htot : (x + y) / m = q := by rw [hq, mul_comm, Nat.mul_div_cancel _ hm]
      omega
  have hc1_eq : c 0 = m * a1 := (Nat.mul_div_cancel' hcoord1).symm
  have hc26_eq : c 1 + c 5 = m * (a2 + a6) := by
    dsimp only [a2, a6]; rw [floor_add_ceil _ _ hm_c16, Nat.mul_div_cancel' hm_c16]
  have hc36_eq : c 2 + c 5 = m * (a3 + a6) := by
    dsimp only [a3, a6]; rw [floor_add_ceil _ _ hm_c26, Nat.mul_div_cancel' hm_c26]
  have ha6_le_ceil : a6 ≤ (c 5 + c 6 + m - 1) / m :=
    Nat.div_le_div_right (by omega)
  have hc467_eq : c 3 + c 5 + c 6 = m * (a4 + a6 + a7) := by
    have h1 : a4 + (a6 + a7) = (c 3 + (c 5 + c 6)) / m := by
      have ha67 : a6 + a7 = (c 5 + c 6 + m - 1) / m := Nat.add_sub_of_le ha6_le_ceil
      rw [ha67]; exact floor_add_ceil (c 3) (c 5 + c 6) (by simpa [add_assoc] using hm_c367)
    rw [add_assoc a4 a6 a7, h1, ← add_assoc, Nat.mul_div_cancel' hm_c367]
  have hc567_eq : c 4 + c 5 + c 6 = m * (a5 + a6 + a7) := by
    have h1 : a5 + (a6 + a7) = (c 4 + (c 5 + c 6)) / m := by
      have ha67 : a6 + a7 = (c 5 + c 6 + m - 1) / m := Nat.add_sub_of_le ha6_le_ceil
      rw [ha67]; exact floor_add_ceil (c 4) (c 5 + c 6) (by simpa [add_assoc] using hm_c467)
    rw [add_assoc a5 a6 a7, h1, ← add_assoc, Nat.mul_div_cancel' hm_c467]
  have hc0_le : c 0 ≤ 3 * m - 1 := hc_le 0
  have hc1_le : c 1 ≤ 3 * m - 1 := hc_le 1
  have hc2_le : c 2 ≤ 3 * m - 1 := hc_le 2
  have hc3_le : c 3 ≤ 2 * m - 1 := hc_le 3
  have hc4_le : c 4 ≤ 2 * m - 1 := hc_le 4
  have hc5_le : c 5 ≤ 2 * m := hc_le 5
  have hc6_le : c 6 ≤ 2 * m := hc_le 6
  have ha1_lt : a1 < 3 := Nat.div_lt_of_lt_mul (by omega)
  have ha2_lt : a2 < 3 := Nat.div_lt_of_lt_mul (by omega)
  have ha3_lt : a3 < 3 := Nat.div_lt_of_lt_mul (by omega)
  have ha4_lt : a4 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have ha5_lt : a5 < 2 := Nat.div_lt_of_lt_mul (by omega)
  have ha6_lt : a6 < 3 := Nat.div_lt_of_lt_mul (by omega)
  have ha7_lt : a7 < 3 := by
    dsimp only [a7, a6]
    have hdiv : (c 5 + c 6 + m - 1) / m ≤ 2 + (c 5 + m - 1) / m := by
      calc (c 5 + c 6 + m - 1) / m
          ≤ (2 * m + (c 5 + m - 1)) / m := Nat.div_le_div_right (by omega)
        _ = 2 + (c 5 + m - 1) / m := by rw [mul_comm 2 m, Nat.mul_add_div hm]
    omega
  have hr1 : (a1 + a2 + a6) % 3 = 0 := by
    obtain ⟨k, hk⟩ := hcoord2
    have hmul : m * (a1 + a2 + a6) = m * (3 * k) := by
      calc m * (a1 + a2 + a6) = m * a1 + m * (a2 + a6) := by ring
        _ = c 0 + (c 1 + c 5) := by rw [← hc1_eq, ← hc26_eq]
        _ = 3 * m * k := by linarith
        _ = m * (3 * k) := by ring
    have := Nat.eq_of_mul_eq_mul_left hm hmul
    omega
  have hr2 : (2 * a1 + a3 + a6) % 3 = 0 := by
    obtain ⟨k, hk⟩ := hcoord3
    have hmul : m * (2 * a1 + a3 + a6) = m * (3 * k) := by
      calc m * (2 * a1 + a3 + a6) = 2 * (m * a1) + m * (a3 + a6) := by ring
        _ = 2 * c 0 + (c 2 + c 5) := by rw [← hc1_eq, ← hc36_eq]
        _ = 3 * m * k := by linarith
        _ = m * (3 * k) := by ring
    have := Nat.eq_of_mul_eq_mul_left hm hmul
    omega
  have hr3 : (a1 + a4 + a6 + a7) % 3 = 0 := by
    obtain ⟨k, hk⟩ := hcoord4
    have hmul : m * (a1 + a4 + a6 + a7) = m * (3 * k) := by
      calc m * (a1 + a4 + a6 + a7) = m * a1 + m * (a4 + a6 + a7) := by ring
        _ = c 0 + (c 3 + c 5 + c 6) := by rw [← hc1_eq, ← hc467_eq]
        _ = 3 * m * k := by linarith
        _ = m * (3 * k) := by ring
    have := Nat.eq_of_mul_eq_mul_left hm hmul
    omega
  have hr4 : (5 * a1 + a2 + a3 + a5 + 3 * a6 + a7) % 6 = 0 := by
    obtain ⟨k, hk⟩ := hcoord5
    have hmul : m * (5 * a1 + a2 + a3 + a5 + 3 * a6 + a7) = m * (6 * k) := by
      calc m * (5 * a1 + a2 + a3 + a5 + 3 * a6 + a7)
          = 5 * (m * a1) + m * (a2 + a6) + m * (a3 + a6) + m * (a5 + a6 + a7) := by ring
        _ = 5 * c 0 + (c 1 + c 5) + (c 2 + c 5) + (c 4 + c 5 + c 6) := by
            rw [← hc1_eq, ← hc26_eq, ← hc36_eq, ← hc567_eq]
        _ = 5 * c 0 + c 1 + c 2 + c 4 + 3 * c 5 + c 6 := by ring
        _ = 6 * m * k := hk
        _ = m * (6 * k) := by ring
    have := Nat.eq_of_mul_eq_mul_left hm hmul
    omega
  have hzero := rank_five_reduced_system_trivial ⟨a1, ha1_lt⟩ ⟨a2, ha2_lt⟩ ⟨a3, ha3_lt⟩
    ⟨a4, ha4_lt⟩ ⟨a5, ha5_lt⟩ ⟨a6, ha6_lt⟩ ⟨a7, ha7_lt⟩ hr1 hr2 hr3 hr4
  rcases hzero with ⟨ha1_0, ha2_0, ha3_0, ha4_0, ha5_0, ha6_0, ha7_0⟩
  dsimp only at ha1_0 ha2_0 ha3_0 ha4_0 ha5_0 ha6_0 ha7_0
  have hc0_0 : c 0 = 0 := by rw [hc1_eq, ha1_0, mul_zero]
  have hc15_0 : c 1 + c 5 = 0 := by rw [hc26_eq, ha2_0, ha6_0, add_zero, mul_zero]
  have hc25_0 : c 2 + c 5 = 0 := by rw [hc36_eq, ha3_0, ha6_0, add_zero, mul_zero]
  have hc356_0 : c 3 + c 5 + c 6 = 0 := by rw [hc467_eq, ha4_0, ha6_0, ha7_0]; simp
  have hc456_0 : c 4 + c 5 + c 6 = 0 := by rw [hc567_eq, ha5_0, ha6_0, ha7_0]; simp
  have hc_all_0 : ∀ i : Fin 7, c i = 0 := fun i ↦ by
    fin_cases i
    · exact hc0_0
    · change c 1 = 0; omega
    · change c 2 = 0; omega
    · change c 3 = 0; omega
    · change c 4 = 0; omega
    · change c 5 = 0; omega
    · change c 6 = 0; omega
  obtain ⟨idx₀, hidx₀⟩ := hVne
  let p₀ := sigEquiv idx₀
  have hp₀_mem : p₀ ∈ V' := Finset.mem_map.mpr ⟨idx₀, hidx₀, rfl⟩
  have hc_pos : 0 < c p₀.1 := by
    rw [← hc_card p₀.1]
    exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, rfl⟩⟩
  have hcz := hc_all_0 p₀.1
  omega

/-- **Explicit rank $\ge 5$ lower bound** (`\label{thm:rank-five}`): for all $r \ge 5$ and
$m \ge 1$, $\delta(F_{m,r}) = D(F_{m,r}) - D^*(F_{m,r}) \ge m$. -/
theorem davenportExcess_wangGroupF {m r : ℕ} [NeZero m] (hr : 5 ≤ r) (hm : 1 ≤ m) :
    m ≤ davenportConstant (WangGroupF m r) - invariantFactorDavenportBound (WangGroupF m r) := by
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  obtain ⟨s, hs⟩ := exists_isZeroSumFree_wangGroupF5 m hm
  obtain ⟨t, ht⟩ := pad_pi_zmod_zero_sum_free (m := m) (r := r - 5) hs
  let e0 : ZMod m ≃+ (Fin 1 → ZMod m) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], map_add' := fun _ _ ↦ rfl }
  let e1 : (ZMod m × (Fin (r - 5) → ZMod m)) ≃+ (Fin (r - 4) → ZMod m) :=
    (e0.prodCongr (.refl _)).trans
      (splitSumPiAddEquiv (M := ZMod m) (by omega : 1 + (r - 5) = r - 4))
  let e : wangGroupF5 m × (Fin (r - 5) → ZMod m) ≃+ WangGroupF m r :=
    { toFun := fun ⟨⟨z, y, c⟩, f⟩ ↦ (e1 (z, f), y, c)
      invFun := fun ⟨w, y, c⟩ ↦ (((e1.symm w).1, y, c), (e1.symm w).2)
      left_inv := fun ⟨⟨z, y, c⟩, f⟩ ↦ by simp
      right_inv := fun ⟨w, y, c⟩ ↦ by simp
      map_add' := fun ⟨⟨z₁, y₁, c₁⟩, f₁⟩ ⟨⟨z₂, y₂, c₂⟩, f₂⟩ ↦
        Prod.ext (e1.map_add (z₁, f₁) (z₂, f₂)) rfl }
  have hlt := lt_davenportConstant_iff.mpr ⟨e ∘ t, e.isZeroSumFree_comp_iff.mpr ht⟩
  have hbound := invariantFactorDavenportBound_wangGroupF (m := m) (by omega : 4 ≤ r) hm
  have hlen : 17 * m - 5 + (r - 5) * (m - 1) + 1 = (r + 12) * m - r + 1 := by
    have h1 : 5 ≤ 17 * m := by omega
    have h2 : r ≤ (r + 12) * m := by
      have : r ≤ (r + 12) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 12) hm)
    zify [hm, hr, h1, h2]
    ring
  have hle : (r + 12) * m - r + 1 ≤ davenportConstant (WangGroupF m r) := by omega
  have hadd : (r + 11) * m - r + 1 + m = (r + 12) * m - r + 1 := by
    have h1 : r ≤ (r + 11) * m := by
      have : r ≤ (r + 11) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 11) hm)
    have h2 : r ≤ (r + 12) * m := by
      have : r ≤ (r + 12) * 1 := by omega
      exact this.trans (Nat.mul_le_mul_left (r + 12) hm)
    zify [h1, h2]
    ring
  rw [hbound]
  omega

/-! ### 2. Least unbounded excess rank (`\label{prob:least-rank}`, `\label{prop:least-rank}`) -/

/-- Property that Davenport excess $\delta(G)$ is unbounded among finite abelian groups $G$ of
rank $r$ (`\label{prob:least-rank}`). -/
def HasUnboundedDavenportExcessAtRank (r : ℕ) : Prop :=
  ∀ M : ℕ, ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
    AddGroup.rank G = r ∧ M < davenportExcess G

/-- Definitional unfolding of `HasUnboundedDavenportExcessAtRank`. -/
theorem hasUnboundedDavenportExcessAtRank_def (r : ℕ) :
    HasUnboundedDavenportExcessAtRank r =
      ∀ M : ℕ, ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
        AddGroup.rank G = r ∧ M < davenportExcess G := by rfl

private lemma exists_nontrivial_rank_eq_and_lt_davenportExcess {r : ℕ} (hr : 5 ≤ r) (M : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = r ∧ M < davenportConstant G - invariantFactorDavenportBound G := by
  let m : ℕ := M + 2
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hnt : Nontrivial (WangGroupF m r) := ⟨⟨0, (0, 0, 1), by
    intro h
    have h6 : (0 : ZMod (6 * m)) = 1 := congrArg (fun x : WangGroupF m r ↦ x.2.2) h
    have : Fact (1 < 6 * m) := ⟨by omega⟩
    exact zero_ne_one h6⟩⟩
  refine ⟨WangGroupF m r, inferInstance, inferInstance, hnt,
    rank_wangGroupF (by omega) hm2, ?_⟩
  have hex := davenportExcess_wangGroupF hr hm1
  omega

/-- Existence of a rank $r$ (in fact $r = 5$) at which $\delta(G)$ is unbounded
(`\label{prop:least-rank}`). -/
theorem exists_leastUnboundedExcessRank : ∃ r : ℕ, HasUnboundedDavenportExcessAtRank r := by
  refine ⟨5, fun M ↦ ?_⟩
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ :=
    exists_nontrivial_rank_eq_and_lt_davenportExcess (r := 5) (by decide) M
  exact ⟨G, instG, finG, ntG, hrk, by rwa [davenportExcess_def]⟩

/-- The least rank $r_0$ at which $\sup_{\mathrm{rank}(G) = r_0} \delta(G) = \infty$
(`\label{prob:least-rank}`). -/
noncomputable def leastUnboundedExcessRank : ℕ :=
  @Nat.find HasUnboundedDavenportExcessAtRank (Classical.decPred _) exists_leastUnboundedExcessRank

/-- Definitional unfolding of `leastUnboundedExcessRank`. -/
theorem leastUnboundedExcessRank_def :
    leastUnboundedExcessRank =
      @Nat.find HasUnboundedDavenportExcessAtRank (Classical.decPred _)
        exists_leastUnboundedExcessRank := by rfl

/-- Upper bound $r_0 \le 5$ (`\label{prop:least-rank}`). -/
theorem leastUnboundedExcessRank_le_five : leastUnboundedExcessRank ≤ 5 := by
  rw [leastUnboundedExcessRank_def]
  refine @Nat.find_min' _ (Classical.decPred _) exists_leastUnboundedExcessRank 5 ?_
  rw [hasUnboundedDavenportExcessAtRank_def]
  intro M
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ :=
    exists_nontrivial_rank_eq_and_lt_davenportExcess (r := 5) le_rfl M
  exact ⟨G, instG, finG, ntG, hrk, by rwa [davenportExcess_def]⟩

/-- Lower bound $3 \le r_0$ (`\label{prop:least-rank}`), using $D(G) = D^*(G)$ for groups of
rank at most two (`DavenportRankTwo`). -/
theorem three_le_leastUnboundedExcessRank : 3 ≤ leastUnboundedExcessRank := by
  have hspec : HasUnboundedDavenportExcessAtRank leastUnboundedExcessRank := by
    rw [leastUnboundedExcessRank_def]
    exact @Nat.find_spec _ (Classical.decPred _) exists_leastUnboundedExcessRank
  by_contra hlt
  obtain ⟨G, _, _, _, hrk, hgt⟩ := hspec 0
  have heq := davenportConstant_eq_invariantFactorDavenportBound_of_rank_le_two
    (by omega : AddGroup.rank G ≤ 2)
  rw [davenportExcess_def, heq, Nat.sub_self] at hgt
  omega

private lemma dvd_of_isChain_cons : ∀ {a : ℕ} {rest : List ℕ},
    List.IsChain (· ∣ ·) (a :: rest) → ∀ y ∈ rest, a ∣ y
  | _, [], _, _, hy => by simp at hy
  | a, b :: rest, hc, y, hy => by
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hc.1
      · exact hc.1.trans (dvd_of_isChain_cons hc.2 y hy')

private lemma hasUnboundedDavenportExcessAtRank_succ {r : ℕ}
    (hr : HasUnboundedDavenportExcessAtRank r) :
    HasUnboundedDavenportExcessAtRank (r + 1) := by
  intro M
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ := hr M
  have hchain := isInvariantFactorChain_invariantFactors G
  have hne : invariantFactors G ≠ [] := by
    intro hnil
    let _ := invariantFactors_eq_nil_iff.mp hnil
    exact false_of_nontrivial_of_subsingleton G
  let n₁ : ℕ := (invariantFactors G)[0]'(List.length_pos_iff.mpr hne)
  have hn₁_mem : n₁ ∈ invariantFactors G := List.getElem_mem _
  have hn₁_gt1 : 1 < n₁ := hchain.one_lt hn₁_mem
  have : NeZero n₁ := ⟨by omega⟩
  have hn₁_dvd : ∀ y ∈ invariantFactors G, n₁ ∣ y := by
    intro y hy
    rcases hEq : invariantFactors G with _ | ⟨a, rest⟩
    · simp [hEq] at hy
    · have ha : n₁ = a := by simp [n₁, hEq]
      subst ha
      rw [hEq, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact dvd_rfl
      · rw [isInvariantFactorChain_iff, hEq] at hchain
        exact dvd_of_isChain_cons hchain.2 y hy'
  let H := ZMod n₁ × G
  have hchain_H : IsInvariantFactorChain (n₁ :: invariantFactors G) := by
    rw [isInvariantFactorChain_iff] at hchain ⊢
    refine ⟨List.forall_mem_cons.mpr ⟨hn₁_gt1, hchain.1⟩, hchain.2.cons fun y hy ↦ ?_⟩
    exact hn₁_dvd y (List.mem_of_mem_head? hy)
  obtain ⟨_, ⟨eG⟩⟩ := invariantFactors_eq_iff.mp (rfl : invariantFactors G = invariantFactors G)
  let e1 : ZMod n₁ ≃+ (Fin 1 → ZMod n₁) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ by rw [Fin.eq_zero i], map_add' := fun _ _ ↦ rfl }
  let eH : H ≃+ ∀ i : Fin (n₁ :: invariantFactors G).length, ZMod (n₁ :: invariantFactors G)[i] :=
    ((e1.trans (piReplicateZModEquiv (k := 1) (m := n₁))).prodCongr eG).trans piAppendAddEquiv
  have hinv_H : invariantFactors H = n₁ :: invariantFactors G :=
    invariantFactors_of_list_equiv hchain_H eH
  have hrk_H : AddGroup.rank H = r + 1 := by
    rw [rank_eq_length_invariantFactors, hinv_H, List.length_cons,
      ← rank_eq_length_invariantFactors, hrk]
  have hbound_H : invariantFactorDavenportBound H =
      invariantFactorDavenportBound G + (n₁ - 1) := by
    rw [invariantFactorDavenportBound_def, hinv_H, List.map_cons, List.sum_cons,
      invariantFactorDavenportBound_def]
    omega
  have hd_H : davenportConstant G + (n₁ - 1) ≤ davenportConstant H := by
    have hprod := add_davenportConstant_sub_one_le_prod (ZMod n₁) G
    have h1 := one_le_davenportConstant G
    rw [davenportConstant_zmod n₁] at hprod
    dsimp only [H]
    omega
  have hex_le : davenportExcess G ≤ davenportExcess H := by
    have h1 := invariantFactorDavenportBound_le_davenportConstant G
    rw [davenportExcess_def, davenportExcess_def, hbound_H]
    omega
  have : Fact (1 < n₁) := ⟨hn₁_gt1⟩
  have hnt_H : Nontrivial H := ⟨⟨0, (1, 0), fun h ↦ zero_ne_one (congrArg Prod.fst h)⟩⟩
  exact ⟨H, inferInstance, inferInstance, hnt_H, hrk_H, lt_of_lt_of_le hgt hex_le⟩

/-- Unboundedness of Davenport excess holds at every fixed rank $r \ge r_0$
(`\label{prop:least-rank}`). -/
theorem unbounded_davenportExcess_of_ge_leastUnboundedExcessRank {r : ℕ}
    (hr : leastUnboundedExcessRank ≤ r) : HasUnboundedDavenportExcessAtRank r := by
  have hspec : HasUnboundedDavenportExcessAtRank leastUnboundedExcessRank := by
    rw [leastUnboundedExcessRank_def]
    exact @Nat.find_spec _ (Classical.decPred _) exists_leastUnboundedExcessRank
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction k with
  | zero => simpa using hspec
  | succ k ih =>
      rw [Nat.add_succ]
      exact hasUnboundedDavenportExcessAtRank_succ (ih (Nat.le_add_right _ _))

/-! ### 3. Section 6 lower bounds (`\label{cor:main}`, `\label{prob:liu}`,
`\label{prop:rank-exponent-lower}`) -/

/-- Fixed-rank unboundedness of Davenport excess (`\label{cor:main}`, part 1): for every fixed
rank $r \ge 5$ and bound $M \in \mathbb{N}$, there exists a nontrivial finite abelian group $G$ of
rank $r$ with $\delta(G) > M$. -/
theorem unbounded_davenportExcess_of_rank_ge_five {r : ℕ} (hr : 5 ≤ r) (M : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = r ∧ M < davenportConstant G - invariantFactorDavenportBound G := by
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ := exists_nontrivial_rank_eq_and_lt_davenportExcess hr M
  exact ⟨G, instG, finG, ntG, hrk, hgt⟩

/-- Negative resolution of the Geroldinger--Grynkiewicz--Zhong rank-bound problem
(`\label{prob:rank-bound}`, `\label{cor:main}`). -/
theorem not_rankBoundProblem : ¬ RankBoundProblem := by
  intro hprob
  rw [rankBoundProblem_def] at hprob
  rcases hprob with ⟨f, -, hf⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (f 5)
  obtain ⟨G, _, _, _, hrk, hgt⟩ :=
    exists_nontrivial_rank_eq_and_lt_davenportExcess (r := 5) (by decide) M
  have hspec := hf G
  rw [hrk] at hspec
  have hgt_r : (M : ℝ) < ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) := by
    exact_mod_cast hgt
  linarith

/-- Negative resolution of the linear Geroldinger--Grynkiewicz--Zhong rank-bound problem
(`\label{prob:rank-bound}`, `\label{cor:main}`). -/
theorem not_linearRankBoundProblem : ¬ LinearRankBoundProblem := by
  intro hprob
  rw [linearRankBoundProblem_def] at hprob
  rcases hprob with ⟨c, -, hc⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (5 * c)
  obtain ⟨G, _, _, _, hrk, hgt⟩ :=
    exists_nontrivial_rank_eq_and_lt_davenportExcess (r := 5) (by decide) M
  have hspec := hc G
  rw [hrk] at hspec
  have hgt_r : (M : ℝ) < ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) := by
    exact_mod_cast hgt
  norm_num at hspec
  linarith

/-- Unboundedness of $\delta(G) / \mathrm{rank}(G)$ (`\label{cor:main}`, part 2, answering Liu's
`\label{prob:liu}`): the ratio $\delta(G) / \mathrm{rank}(G)$ is unbounded even among finite
abelian groups of rank $5$. -/
theorem unbounded_davenportExcess_div_rank_five (B : ℝ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = 5 ∧
        B < ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) /
          (AddGroup.rank G : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 (5 * B))
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ :=
    exists_nontrivial_rank_eq_and_lt_davenportExcess (r := 5) (by decide) K
  refine ⟨G, instG, finG, ntG, hrk, ?_⟩
  rw [hrk]
  have hgt_r : (K : ℝ) < ((davenportConstant G - invariantFactorDavenportBound G : ℕ) : ℝ) := by
    exact_mod_cast hgt
  have h5B : 5 * B < (K : ℝ) := (le_max_right 0 (5 * B)).trans_lt hK
  linarith

/-- Negative resolution of finiteness in Liu's problem (`\label{prob:liu}`, `\label{cor:main}`). -/
theorem not_hasFiniteLiuSupremum : ¬ HasFiniteLiuSupremum := by
  rw [hasFiniteLiuSupremum_def]
  rintro ⟨B, hB⟩
  obtain ⟨G, _, _, _, _, hgt⟩ := unbounded_davenportExcess_div_rank_five B
  have hle := hB G
  rw [davenportExcess_def] at hle
  linarith

/-- Exact evaluation $\sup_G \delta(G)/r(G) = \infty$ (`\label{prob:liu}`, `\label{cor:main}`). -/
theorem liuSupremum_eq_top : liuSupremum = ⊤ := by
  rw [liuSupremum_def, sSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot =>
      obtain ⟨G, instG, finG, ntG, _, _⟩ := unbounded_davenportExcess_div_rank_five 0
      exact ⟨(((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal),
        ⟨G, instG, finG, ntG, rfl⟩, EReal.bot_lt_coe _⟩
  | coe r =>
      obtain ⟨G, instG, finG, ntG, _, hgt⟩ := unbounded_davenportExcess_div_rank_five r
      refine ⟨(((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal),
        ⟨G, instG, finG, ntG, rfl⟩, ?_⟩
      rw [EReal.coe_lt_coe_iff, davenportExcess_def]
      exact hgt
  | top => exact (lt_irrefl ⊤ hb).elim

/-- Exact fixed-rank evaluation $\sup_{r(G) = r} \delta(G) = \infty$ for $r \ge 5$
(`\label{cor:main}`). -/
theorem rankDavenportExcessSupremum_eq_top {r : ℕ} (hr : 5 ≤ r) :
    sSup {x : EReal | ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = r ∧ x = ((davenportExcess G : ℕ) : EReal)} = ⊤ := by
  rw [sSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot =>
      obtain ⟨G, instG, finG, ntG, hrk, _⟩ := unbounded_davenportExcess_of_rank_ge_five hr 0
      refine ⟨((davenportExcess G : ℕ) : EReal), ⟨G, instG, finG, ntG, hrk, rfl⟩, ?_⟩
      exact EReal.bot_lt_coe ((davenportExcess G : ℕ) : ℝ)
  | coe y =>
      obtain ⟨M, hM⟩ := exists_nat_gt y
      obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ := unbounded_davenportExcess_of_rank_ge_five hr M
      refine ⟨((davenportExcess G : ℕ) : EReal), ⟨G, instG, finG, ntG, hrk, rfl⟩, ?_⟩
      change (y : EReal) < (((davenportExcess G : ℕ) : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff, davenportExcess_def]
      exact hM.trans (by exact_mod_cast hgt)
  | top => exact (lt_irrefl ⊤ hb).elim

/-- Exact rank-five evaluation $\sup_{r(G) = 5} \delta(G) / r(G) = \infty$
(`\label{cor:main}`). -/
theorem rankFiveLiuSupremum_eq_top :
    sSup {x : EReal | ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = 5 ∧
        x = (((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal)} = ⊤ := by
  rw [sSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot =>
      obtain ⟨G, instG, finG, ntG, hrk, _⟩ := unbounded_davenportExcess_div_rank_five 0
      exact ⟨(((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal),
        ⟨G, instG, finG, ntG, hrk, rfl⟩, EReal.bot_lt_coe _⟩
  | coe y =>
      obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ := unbounded_davenportExcess_div_rank_five y
      refine ⟨(((davenportExcess G : ℕ) : ℝ) / (AddGroup.rank G : ℝ) : EReal),
        ⟨G, instG, finG, ntG, hrk, rfl⟩, ?_⟩
      rw [EReal.coe_lt_coe_iff, davenportExcess_def]
      exact hgt
  | top => exact (lt_irrefl ⊤ hb).elim

/-- The direct-sum family $H_{m,r} = F_{m,5}^{\oplus \lfloor r/5 \rfloor} \oplus C_m^{r \bmod 5}$
for the linear rank–exponent lower bound (`\label{prop:rank-exponent-lower}`). -/
abbrev WangGroupH (m r : ℕ) : Type :=
  (Fin (r / 5) → WangGroupF m 5) × (Fin (r % 5) → ZMod m)

private def wangGroupHChainEquiv (m r : ℕ) :
    WangGroupH m r ≃+
      ∀ i : Fin (List.replicate (r / 5 + r % 5) m ++
        (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate (r / 5) (6 * m))).length,
        ZMod (List.replicate (r / 5 + r % 5) m ++
          (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate (r / 5) (6 * m)))[i] := by
  let q := r / 5
  let k := r % 5
  let eF1 : (Fin q → WangGroupF m 5) ≃+
      (Fin q → Fin 1 → ZMod m) × (Fin q → Fin 3 → ZMod (3 * m)) × (Fin q → ZMod (6 * m)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
      invFun := fun ⟨f1, f2, f3⟩ i ↦ (f1 i, f2 i, f3 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eq1 : (Fin q → Fin 1 → ZMod m) ≃+ (Fin q → ZMod m) :=
    { toFun := fun f i ↦ f i 0
      invFun := fun g i _ ↦ g i
      left_inv := fun f ↦ funext fun i ↦ funext fun j ↦ by rw [Fin.eq_zero j]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eIdx3 : Fin q × Fin 3 ≃ Fin (3 * q) :=
    finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm q 3)).toEquiv
  let eq3 : (Fin q → Fin 3 → ZMod (3 * m)) ≃+ (Fin (3 * q) → ZMod (3 * m)) :=
    { toFun := fun f idx ↦ f (eIdx3.symm idx).1 (eIdx3.symm idx).2
      invFun := fun g i j ↦ g (eIdx3 (i, j))
      left_inv := fun f ↦ funext fun i ↦ funext fun j ↦ by simp
      right_inv := fun g ↦ funext fun idx ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  let em : ((Fin q → ZMod m) × (Fin k → ZMod m)) ≃+ (Fin (q + k) → ZMod m) :=
    splitSumPiAddEquiv (M := ZMod m) rfl
  let stepRearr : WangGroupH m r ≃+
      (Fin (q + k) → ZMod m) × (Fin (3 * q) → ZMod (3 * m)) × (Fin q → ZMod (6 * m)) :=
    { toFun := fun ⟨fF, fk⟩ ↦
        let ⟨f1, f2, f3⟩ := eF1 fF
        (em (eq1 f1, fk), eq3 f2, f3)
      invFun := fun ⟨fm, f3m, f6m⟩ ↦
        let ⟨fq, fk⟩ := em.symm fm
        (eF1.symm (eq1.symm fq, eq3.symm f3m, f6m), fk)
      left_inv := fun ⟨fF, fk⟩ ↦ by simp
      right_inv := fun ⟨fm, f3m, f6m⟩ ↦ by simp
      map_add' := fun ⟨fF₁, fk₁⟩ ⟨fF₂, fk₂⟩ ↦
        Prod.ext (em.map_add (eq1 (eF1 fF₁).1, fk₁) (eq1 (eF1 fF₂).1, fk₂)) rfl }
  let eTail : (Fin (3 * q) → ZMod (3 * m)) × (Fin q → ZMod (6 * m)) ≃+
      ∀ i : Fin (List.replicate (3 * q) (3 * m) ++ List.replicate q (6 * m)).length,
        ZMod (List.replicate (3 * q) (3 * m) ++ List.replicate q (6 * m))[i] :=
    ((piReplicateZModEquiv (k := 3 * q) (m := 3 * m)).prodCongr
      (piReplicateZModEquiv (k := q) (m := 6 * m))).trans piAppendAddEquiv
  exact stepRearr.trans
    (((piReplicateZModEquiv (k := q + k) (m := m)).prodCongr eTail).trans piAppendAddEquiv)

private lemma isInvariantFactorChain_wangGroupH {m r : ℕ} (hm : 2 ≤ m) :
    IsInvariantFactorChain (List.replicate (r / 5 + r % 5) m ++
      (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate (r / 5) (6 * m))) := by
  have hm1 : 1 < m := by omega
  have hm3 : 1 < 3 * m := by omega
  have hm6 : 1 < 6 * m := by omega
  have h6 : IsInvariantFactorChain (List.replicate (r / 5) (6 * m)) := by
    simpa using isInvariantFactorChain_replicate_append hm6 isInvariantFactorChain_nil
      (by simp) (r / 5)
  have h36 : IsInvariantFactorChain
      (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate (r / 5) (6 * m)) := by
    refine isInvariantFactorChain_replicate_append hm3 h6 ?_ (3 * (r / 5))
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact ⟨2, by ring⟩
  refine isInvariantFactorChain_replicate_append hm1 h36 ?_ (r / 5 + r % 5)
  intro x hx
  rcases List.mem_append.mp hx with hx' | hx'
  · rw [(List.mem_replicate.mp hx').2]; exact ⟨3, by ring⟩
  · rw [(List.mem_replicate.mp hx').2]; exact ⟨6, by ring⟩

/-- Canonical invariant factors of `WangGroupH m r` for $m \ge 2$. -/
theorem invariantFactors_wangGroupH {m r : ℕ} [NeZero m] (hm : 2 ≤ m) :
    invariantFactors (WangGroupH m r) =
      List.replicate (r / 5 + r % 5) m ++
        (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate (r / 5) (6 * m)) := by
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  exact invariantFactors_of_list_equiv (isInvariantFactorChain_wangGroupH hm)
    (wangGroupHChainEquiv m r)

/-- For $m \ge 2$, `AddGroup.rank (WangGroupH m r) = r`. -/
theorem rank_wangGroupH {m r : ℕ} [NeZero m] (hm : 2 ≤ m) :
    AddGroup.rank (WangGroupH m r) = r := by
  rw [rank_eq_length_invariantFactors, invariantFactors_wangGroupH hm]
  simp
  omega

/-- For $r \ge 5$ and $m \ge 2$, `AddMonoid.exponent (WangGroupH m r) = 6 * m`. -/
theorem exponent_wangGroupH {m r : ℕ} (hr : 5 ≤ r) (hm : 2 ≤ m) :
    AddMonoid.exponent (WangGroupH m r) = 6 * m := by
  have : NeZero m := ⟨by omega⟩
  have hq : 1 ≤ r / 5 := by omega
  have hinv := invariantFactors_wangGroupH (r := r) hm
  have hne : invariantFactors (WangGroupH m r) ≠ [] := by
    rw [hinv]
    intro h
    have hlen := congrArg List.length h
    simp at hlen
    omega
  rw [← getLast_invariantFactors_eq_exponent hne]
  have hlast : (invariantFactors (WangGroupH m r)).getLast hne = 6 * m := by
    obtain ⟨q', hq'⟩ : ∃ q', r / 5 = q' + 1 := ⟨r / 5 - 1, by omega⟩
    have hlist : invariantFactors (WangGroupH m r) =
        (List.replicate (r / 5 + r % 5) m ++
          (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate q' (6 * m))) ++ [6 * m] := by
      rw [hinv, hq', List.replicate_succ', List.append_assoc, List.append_assoc]
    have hne' : (List.replicate (r / 5 + r % 5) m ++
        (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate q' (6 * m))) ++ [6 * m] ≠ [] := by
      simp
    calc (invariantFactors (WangGroupH m r)).getLast hne
        = ((List.replicate (r / 5 + r % 5) m ++
            (List.replicate (3 * (r / 5)) (3 * m) ++ List.replicate q' (6 * m))) ++ [6 * m]).getLast
              hne' := by congr 1
      _ = 6 * m := List.getLast_append_singleton _
  exact hlast

/-- Exact invariant-factor Davenport bound of `WangGroupH m r` for $m \ge 2$:
$D^*(H_{m,r}) = 1 + (r \bmod 5)(m - 1) + \lfloor r/5 \rfloor (16m - 5)$. -/
theorem invariantFactorDavenportBound_wangGroupH {m r : ℕ} [NeZero m] (hm : 2 ≤ m) :
    invariantFactorDavenportBound (WangGroupH m r) =
      1 + (r % 5) * (m - 1) + (r / 5) * (16 * m - 5) := by
  rw [invariantFactorDavenportBound_def, invariantFactors_wangGroupH hm]
  simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hm3 : 1 ≤ 3 * m := by omega
  have hm6 : 1 ≤ 6 * m := by omega
  have h5 : 5 ≤ 16 * m := by omega
  zify [show 1 ≤ m by omega, hm3, hm6, h5]
  ring

private lemma pi_zero_sum_free {G : Type*} [AddCommGroup G] {q n : ℕ}
    {s : Fin n → G} (hs : IsZeroSumFree s) :
    ∃ t : Fin (q * n) → (Fin q → G), IsZeroSumFree t := by
  let t : Fin (q * n) → (Fin q → G) :=
    fun idx ↦ Pi.single (finProdFinEquiv.symm idx).1 (s (finProdFinEquiv.symm idx).2)
  refine ⟨t, ?_⟩
  rw [isZeroSumFree_iff]
  intro S hSne hsum
  obtain ⟨idx₀, hidx₀⟩ := hSne
  let i₀ := (finProdFinEquiv.symm idx₀).1
  let Si : Finset (Fin n) :=
    (S.filter fun idx ↦ (finProdFinEquiv.symm idx).1 = i₀).image
      fun idx ↦ (finProdFinEquiv.symm idx).2
  have hSi_ne : Si.Nonempty :=
    Finset.image_nonempty.mpr ⟨idx₀, Finset.mem_filter.mpr ⟨hidx₀, rfl⟩⟩
  have hinj : Set.InjOn (fun idx ↦ (finProdFinEquiv.symm idx).2)
      ((S.filter fun idx ↦ (finProdFinEquiv.symm idx).1 = i₀) : Set (Fin (q * n))) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    exact finProdFinEquiv.symm.injective (Prod.ext (ha.2.trans hb.2.symm) hab)
  have hSi_sum : ∑ j ∈ Si, s j = 0 := by
    rw [Finset.sum_image hinj]
    have hcoord := congrFun hsum i₀
    simp only [Finset.sum_apply, Pi.zero_apply, t] at hcoord
    rw [← hcoord]
    have hstep : ∑ x ∈ S, (Pi.single (M := fun _ : Fin q ↦ G)
        (finProdFinEquiv.symm x).1 (s (finProdFinEquiv.symm x).2)) i₀ =
        ∑ x ∈ S, if (finProdFinEquiv.symm x).1 = i₀ then s (finProdFinEquiv.symm x).2 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Pi.single_apply, eq_comm]
    rw [hstep, ← Finset.sum_filter]
  exact isZeroSumFree_iff.mp hs Si hSi_ne hSi_sum

/-- Davenport excess lower bound $\delta(H_{m,r}) \ge \lfloor r/5 \rfloor m$ for $m \ge 2$
(`\label{prop:rank-exponent-lower}`). -/
theorem davenportExcess_wangGroupH {m r : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (r / 5) * m ≤
      davenportConstant (WangGroupH m r) - invariantFactorDavenportBound (WangGroupH m r) := by
  have hm1 : 1 ≤ m := by omega
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (6 * m) := ⟨by omega⟩
  obtain ⟨s5, hs5⟩ := exists_isZeroSumFree_wangGroupF5 m hm1
  let e5 : wangGroupF5 m ≃+ WangGroupF m 5 :=
    ({ toFun := fun ⟨z, y, c⟩ ↦ (fun _ ↦ z, y, c)
       invFun := fun ⟨f, y, c⟩ ↦ (f 0, y, c)
       left_inv := fun ⟨_, _, _⟩ ↦ rfl
       right_inv := fun ⟨f, _, _⟩ ↦ Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) rfl
       map_add' := fun _ _ ↦ rfl } : wangGroupF5 m ≃+ WangGroupF m 5)
  have hsF5 : IsZeroSumFree (e5 ∘ s5) := e5.isZeroSumFree_comp_iff.mpr hs5
  obtain ⟨sq, hsq⟩ := pi_zero_sum_free (q := r / 5) hsF5
  obtain ⟨t, ht⟩ := pad_pi_zmod_zero_sum_free (m := m) (r := r % 5) hsq
  have hlt : (r / 5) * (17 * m - 5) + (r % 5) * (m - 1) <
      davenportConstant (WangGroupH m r) :=
    lt_davenportConstant_iff.mpr ⟨t, ht⟩
  have hbound := invariantFactorDavenportBound_wangGroupH (r := r) hm
  rw [hbound]
  have hlen : (r / 5) * (17 * m - 5) + (r % 5) * (m - 1) + 1 =
      1 + (r % 5) * (m - 1) + (r / 5) * (16 * m - 5) + (r / 5) * m := by
    have h17 : 5 ≤ 17 * m := by omega
    have h16 : 5 ≤ 16 * m := by omega
    zify [hm1, h17, h16]
    ring
  have hle : 1 + (r % 5) * (m - 1) + (r / 5) * (16 * m - 5) + (r / 5) * m ≤
      davenportConstant (WangGroupH m r) := by omega
  omega

/-- Linear rank–exponent lower bound (`\label{prop:rank-exponent-lower}`): for every integer
$r \ge 5$, the sequence of groups $G_n = H_{n+2, r}$ ($n \in \mathbb{N}$) consists of pairwise
nonisomorphic nontrivial finite abelian groups of rank $r$ satisfying
$\delta(G_n) \ge \frac{\lfloor r/5 \rfloor}{6} \exp(G_n)$. -/
theorem exists_infinite_rank_exponent_lower_bound {r : ℕ} (hr : 5 ≤ r) :
    ∃ G : ℕ → Type,
      ∃ (_ : ∀ n, AddCommGroup (G n)) (_ : ∀ n, Finite (G n)) (_ : ∀ n, Nontrivial (G n)),
        (∀ n, AddGroup.rank (G n) = r) ∧
        (∀ i j, i ≠ j → IsEmpty (G i ≃+ G j)) ∧
        (∀ n, (((r / 5 : ℕ) : ℝ) / 6) * (AddMonoid.exponent (G n) : ℝ) ≤
          ((davenportConstant (G n) - invariantFactorDavenportBound (G n) : ℕ) : ℝ)) := by
  let G : ℕ → Type := fun n ↦ WangGroupH (n + 2) r
  have hne : ∀ n, NeZero (n + 2) := fun n ↦ ⟨by omega⟩
  have hrk_all : ∀ n, AddGroup.rank (G n) = r := fun n ↦ by
    have : NeZero (n + 2) := hne n
    exact rank_wangGroupH (m := n + 2) (r := r) (by omega)
  have hnt_all : ∀ n, Nontrivial (G n) := fun n ↦ by
    have : NeZero (n + 2) := hne n
    by_contra hnot
    have hsub : Subsingleton (G n) := not_nontrivial_iff_subsingleton.mp hnot
    have hrkn := hrk_all n
    rw [rank_eq_length_invariantFactors, invariantFactors_eq_nil_iff.mpr hsub] at hrkn
    simp at hrkn
    omega
  refine ⟨G, fun _ ↦ inferInstance, fun n ↦ inferInstance, hnt_all,
    hrk_all, fun i j hij ↦ ⟨fun e ↦ hij ?_⟩, fun n ↦ ?_⟩
  · have hexp_eq := AddMonoid.exponent_eq_of_addEquiv e
    rw [exponent_wangGroupH (m := i + 2) hr (by omega),
      exponent_wangGroupH (m := j + 2) hr (by omega)] at hexp_eq
    omega
  · have : NeZero (n + 2) := hne n
    have hexp := exponent_wangGroupH (m := n + 2) hr (by omega)
    have hex := davenportExcess_wangGroupH (m := n + 2) (r := r) (by omega)
    rw [hexp]
    have hex_r : (((r / 5) * (n + 2) : ℕ) : ℝ) ≤
        ((davenportConstant (G n) - invariantFactorDavenportBound (G n) : ℕ) : ℝ) := by
      exact_mod_cast hex
    push_cast at hex_r ⊢
    linarith

/-- **Uniform $1/54$ scale corollary** (Remark following `\label{prop:rank-exponent-lower}`): for
every $r \ge 5$, infinitely many pairwise nonisomorphic nontrivial finite abelian groups $G_n$ of
rank $r$ satisfy $\delta(G_n) \ge \frac{\mathrm{rank}(G_n) \cdot \exp(G_n)}{54}$. -/
theorem exists_infinite_rank_exponent_div_54_lower_bound {r : ℕ} (hr : 5 ≤ r) :
    ∃ G : ℕ → Type,
      ∃ (_ : ∀ n, AddCommGroup (G n)) (_ : ∀ n, Finite (G n)) (_ : ∀ n, Nontrivial (G n)),
        (∀ n, AddGroup.rank (G n) = r) ∧
        (∀ i j, i ≠ j → IsEmpty (G i ≃+ G j)) ∧
        (∀ n, ((AddGroup.rank (G n) : ℝ) * (AddMonoid.exponent (G n) : ℝ)) / 54 ≤
          ((davenportConstant (G n) - invariantFactorDavenportBound (G n) : ℕ) : ℝ)) := by
  obtain ⟨G, instG, finG, ntG, hrk, hnoniso, hbound⟩ := exists_infinite_rank_exponent_lower_bound hr
  refine ⟨G, instG, finG, ntG, hrk, hnoniso, fun n ↦ ?_⟩
  have h1 := hbound n
  rw [hrk n]
  have hq : (r : ℝ) ≤ 9 * ((r / 5 : ℕ) : ℝ) := by
    have hnat : r ≤ 9 * (r / 5) := by omega
    exact_mod_cast hnat
  have hexp_nonneg : (0 : ℝ) ≤ (AddMonoid.exponent (G n) : ℝ) := Nat.cast_nonneg _
  have hscale : ((r : ℝ) * (AddMonoid.exponent (G n) : ℝ)) / 54 ≤
      (((r / 5 : ℕ) : ℝ) / 6) * (AddMonoid.exponent (G n) : ℝ) := by
    nlinarith
  exact hscale.trans h1

end Papers.arxiv_2609_29878

end
