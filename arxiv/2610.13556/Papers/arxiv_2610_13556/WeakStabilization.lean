module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Jiang, Yuhan Jiang, Yiyang Li, Lujia
   Wang, Aitao Zhang, "Disjoint unions and fixed-parameter algorithms for chromatic villainy",
   arXiv:2610.13556, https://arxiv.org/abs/2610.13556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13556.Defs
public import Papers.arxiv_2610_13556.Steinitz
public import Papers.arxiv_2610_13556.WeakComposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Stabilization and Periodicity of Weak Repetition Defects

Formalization of the second half of Section 4.2 ( /
) of Jiang, Jiang, Li, Wang, and Zhang (`arXiv:2610.13556`),
proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13556.weakDefectSeq`, `Papers.arxiv_2610_13556.IsLocalPair`,
  `Papers.arxiv_2610_13556.localPairCost`, `Papers.arxiv_2610_13556.localPairDiff`,
  `Papers.arxiv_2610_13556.IsZeroSumPairList`,
  `Papers.arxiv_2610_13556.IsPrimitiveZeroSumBlock`:
  the weak defect sequence $d_m = m F_k(G) - \beta_k(mG)$, its zero-sum local-pair cost
  characterization, and decomposition into primitive zero-sum blocks of length at most
  $M = (2(k-1)|V(G)|+1)^{k-1}$.
- `Papers.arxiv_2610_13556.weakRepetitionPeriod`,
  `Papers.arxiv_2610_13556.effective_weak_repetition`: **Theorem 4.6** establishing eventual
  periodicity of $\beta_k(mG) = m F_k(G) - c_{m \bmod h}$ for all $m \ge (k-1)M$, minimal
  periodicity of $h = \gcd\{1 \le \ell \le M : \beta_k(\ell G) = \ell F_k(G)\}$, and exactness
  $\beta_k(mG) = m F_k(G) \iff h \mid m$ for $m \ge (k-1)M$.
- `Papers.arxiv_2610_13556.fixingNumber_one_and_paletteWeakVillainy_repGraph_one`: the $k = 1$
  remark $F_1(G) = \beta_1(mG) = 0$.

## Source correspondence

- `chromatic_villainy_unions_recognition.tex` (`arXiv:2610.13556`):
  -  / :
    `weakDefectSeq`, `IsPrimitiveZeroSumBlock`, `exists_primitive_block_decomposition`,
    `weakRepetitionPeriod`, `effective_weak_repetition`,
    `fixingNumber_one_and_paletteWeakVillainy_repGraph_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13556

open SimpleGraph Finset

/-! ### Defect sequence and decomposition into primitive zero-sum blocks -/

section DefectBlocks

/-- The weak repetition defect sequence $d_m = m F_k(G) - \beta_k(mG)$. -/
noncomputable def weakDefectSeq {V : Type*} [Fintype V] (G : SimpleGraph V) (k m : ℕ) : ℕ :=
  m * fixingNumber G k - paletteWeakVillainy (repGraph m G) k

lemma weakDefectSeq_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k m : ℕ) :
    weakDefectSeq G k m = m * fixingNumber G k - paletteWeakVillainy (repGraph m G) k := rfl

@[simp]
lemma weakDefectSeq_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    weakDefectSeq G k 0 = 0 := by simp [weakDefectSeq]

lemma weakDefectSeq_eq_zero_of_dvd {m k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ m)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hc : G.Colorable k) :
    weakDefectSeq G k m = 0 := by
  rw [weakDefectSeq_def, paletteWeakVillainy_repGraph_eq_of_dvd hk hdvd hc, Nat.sub_self]

lemma weakDefectSeq_add_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) (m₁ m₂ : ℕ) :
    weakDefectSeq G k (m₁ + m₂) ≤ weakDefectSeq G k m₁ + weakDefectSeq G k m₂ := by
  have h1 : paletteWeakVillainy (repGraph m₁ G) k ≤ m₁ * fixingNumber G k :=
    paletteWeakVillainy_repGraph_le hc
  have h2 : paletteWeakVillainy (repGraph m₂ G) k ≤ m₂ * fixingNumber G k :=
    paletteWeakVillainy_repGraph_le hc
  have hsum : paletteWeakVillainy (repGraph (m₁ + m₂) G) k =
      paletteWeakVillainy (repGraph m₁ G) k + paletteWeakVillainy (repGraph m₂ G) k +
        maxTransferSurplusNat (repGraph m₁ G) (repGraph m₂ G) k := by
    rw [Iso.paletteWeakVillainy_eq (repGraph_add_iso m₁ m₂ G) k,
      paletteWeakVillainy_sum_eq_nat (repGraph_colorable hc) (repGraph_colorable hc)]
  simp only [weakDefectSeq_def, hsum, Nat.add_mul]
  omega

/-- Predicate for a valid local profile pair $(\mathbf a, \mathbf p) \in \mathcal A_k(G) \times
\mathcal M_k(G)$. -/
def IsLocalPair {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (pair : (Fin k → ℕ) × (Fin k → ℕ)) : Prop :=
  pair.1 ∈ allProfiles G k ∧ pair.2 ∈ feasibleProfilesOf G k

/-- The nonnegative integer cost $F_k(G) - \rho_{G,k}(\mathbf a)$ of a local pair
$(\mathbf a, \mathbf p)$. -/
noncomputable def localPairCost {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (pair : (Fin k → ℕ) × (Fin k → ℕ)) : ℕ :=
  fixingNumber G k - paletteRadius G k pair.1

/-- The projected profile difference $\boldsymbol\delta(\mathbf a, \mathbf p) =
(a_0 - p_0, \ldots, a_{k-2} - p_{k-2}) \in \mathbb Z^{k-1}$. -/
def localPairDiff {k : ℕ} (pair : (Fin k → ℕ) × (Fin k → ℕ)) : Fin (k - 1) → ℤ :=
  fun j ↦ (pair.1 ⟨j.1, by omega⟩ : ℤ) - (pair.2 ⟨j.1, by omega⟩ : ℤ)

lemma abs_localPairDiff_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {pair : (Fin k → ℕ) × (Fin k → ℕ)} (hp : IsLocalPair G k pair) (j : Fin (k - 1)) :
    |localPairDiff pair j| ≤ (Fintype.card V : ℤ) := by
  have ha_le : pair.1 ⟨j.1, by omega⟩ ≤ Fintype.card V :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (⟨j.1, by omega⟩ : Fin k))).trans
      (sum_eq_card_of_mem_allProfiles hp.1).le
  have hp_le : pair.2 ⟨j.1, by omega⟩ ≤ Fintype.card V :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (⟨j.1, by omega⟩ : Fin k))).trans
      (sum_eq_card_of_mem_allProfiles (feasibleProfilesOf_subset_allProfiles G k hp.2)).le
  dsimp only [localPairDiff]
  rw [abs_le]; constructor <;> omega

/-- A list of local profile pairs is a **zero-sum list** if every pair lies in
$\mathcal A_k(G) \times \mathcal M_k(G)$ and the sum of its first components equals the sum of
its second components. -/
def IsZeroSumPairList {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (L : List ((Fin k → ℕ) × (Fin k → ℕ))) : Prop :=
  (∀ x ∈ L, IsLocalPair G k x) ∧ (L.map Prod.fst).sum = (L.map Prod.snd).sum

private lemma list_map_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → ι → M) (c : ι) :
    (L.map f).sum c = (L.map fun x ↦ f x c).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma sum_coord_sum_eq_length_mul_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (L : List ((Fin k → ℕ) × (Fin k → ℕ)))
    (f : (Fin k → ℕ) × (Fin k → ℕ) → (Fin k → ℕ))
    (hf : ∀ x ∈ L, f x ∈ allProfiles G k) :
    ∑ i : Fin k, (L.map f).sum i = L.length * Fintype.card V := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib,
      List.length_cons, Nat.add_mul, one_mul]
    rw [sum_eq_card_of_mem_allProfiles (hf x List.mem_cons_self),
      ih (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy))]
    omega

lemma isZeroSumPairList_iff_localPairDiff_sum_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {L : List ((Fin k → ℕ) × (Fin k → ℕ))}
    (hloc : ∀ x ∈ L, IsLocalPair G k x) :
    IsZeroSumPairList G k L ↔ (L.map localPairDiff).sum = 0 := by
  have hdiff_coord : ∀ j : Fin (k - 1),
      (L.map localPairDiff).sum j =
        ((L.map Prod.fst).sum ⟨j.1, by omega⟩ : ℤ) -
          ((L.map Prod.snd).sum ⟨j.1, by omega⟩ : ℤ) := by
    intro j
    rw [list_map_sum_apply, list_map_sum_apply]
    clear hloc
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, Nat.cast_add]
      rw [ih]
      dsimp only [localPairDiff]
      ring
  refine ⟨fun hz ↦ funext fun j ↦ ?_, fun hdiff ↦ ⟨hloc, funext fun c ↦ ?_⟩⟩
  · rw [hdiff_coord j, hz.2, sub_self]; rfl
  · by_cases hc : c.1 < k - 1
    · have hj := congrFun hdiff ⟨c.1, hc⟩
      rw [hdiff_coord ⟨c.1, hc⟩] at hj
      dsimp only [Pi.zero_apply] at hj
      exact Int.ofNat.inj (sub_eq_zero.mp hj)
    · let last : Fin k := ⟨k - 1, by omega⟩
      have hc_eq : c = last := Fin.ext (by dsimp only [last]; have := c.2; omega)
      rw [hc_eq]
      have htotal_fst : ∑ i : Fin k, (L.map Prod.fst).sum i = L.length * Fintype.card V :=
        sum_coord_sum_eq_length_mul_card L Prod.fst fun x hx ↦ (hloc x hx).1
      have htotal_snd : ∑ i : Fin k, (L.map Prod.snd).sum i = L.length * Fintype.card V :=
        sum_coord_sum_eq_length_mul_card L Prod.snd fun x hx ↦
          feasibleProfilesOf_subset_allProfiles G k (hloc x hx).2
      have hsplit_fst := Finset.add_sum_erase univ (fun i : Fin k ↦ (L.map Prod.fst).sum i)
        (mem_univ last)
      have hsplit_snd := Finset.add_sum_erase univ (fun i : Fin k ↦ (L.map Prod.snd).sum i)
        (mem_univ last)
      have herase_eq : ∑ i ∈ univ.erase last, (L.map Prod.fst).sum i =
          ∑ i ∈ univ.erase last, (L.map Prod.snd).sum i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i.1 < k - 1 := by
          have := i.2; have hne : i.1 ≠ k - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h); omega
        have hj := congrFun hdiff ⟨i.1, hi_lt⟩
        rw [hdiff_coord ⟨i.1, hi_lt⟩] at hj
        dsimp only [Pi.zero_apply] at hj
        exact Int.ofNat.inj (sub_eq_zero.mp hj)
      omega

private lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M]
    (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private lemma sum_finRange_map {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [list_map_sum_eq_fin_sum]
  refine Finset.sum_bij (fun i _ ↦ Fin.cast List.length_finRange i)
    (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨Fin.cast List.length_finRange.symm j, mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp)

/-- Any zero-sum list of local pairs bounds `weakDefectSeq G k L.length` from above by its total
cost. -/
theorem weakDefectSeq_le_sum_localPairCost {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) {L : List ((Fin k → ℕ) × (Fin k → ℕ))}
    (hz : IsZeroSumPairList G k L) :
    weakDefectSeq G k L.length ≤ (L.map (localPairCost G k)).sum := by
  let m := L.length
  let as : Fin m → Fin k → ℕ := fun i ↦ (L[i]).1
  let ps : Fin m → Fin k → ℕ := fun i ↦ (L[i]).2
  have has : ∀ i : Fin m, as i ∈ allProfiles G k := fun i ↦ (hz.1 L[i] (List.getElem_mem _)).1
  have hps : ∀ i : Fin m, ps i ∈ feasibleProfilesOf G k := fun i ↦
    (hz.1 L[i] (List.getElem_mem _)).2
  have hsum_as : ∑ i : Fin m, as i = (L.map Prod.fst).sum :=
    (list_map_sum_eq_fin_sum L Prod.fst).symm
  have hsum_ps : ∑ i : Fin m, ps i = (L.map Prod.snd).sum :=
    (list_map_sum_eq_fin_sum L Prod.snd).symm
  have hp_mem : ∑ i : Fin m, ps i ∈ feasibleProfilesOf (repGraph m G) k :=
    (feasibleProfilesOf_repGraph G _).mpr ⟨ps, hps, rfl⟩
  have hrad_le : ∑ i : Fin m, paletteRadius G k (as i) ≤
      paletteWeakVillainy (repGraph m G) k := by
    calc ∑ i : Fin m, paletteRadius G k (as i)
        ≤ paletteRadius (repGraph m G) k (∑ i : Fin m, as i) :=
          paletteRadius_repGraph_ge_sum hc as has
      _ = paletteRadius (repGraph m G) k (∑ i : Fin m, ps i) := by rw [hsum_as, hsum_ps, hz.2]
      _ ≤ paletteWeakVillainy (repGraph m G) k := paletteRadius_le_paletteWeakVillainy hp_mem
  have hcost_sum : (L.map (localPairCost G k)).sum + ∑ i : Fin m, paletteRadius G k (as i) =
      m * fixingNumber G k := by
    rw [list_map_sum_eq_fin_sum L (localPairCost G k), ← Finset.sum_add_distrib]
    calc ∑ i : Fin m, (localPairCost G k L[i] + paletteRadius G k (as i))
        = ∑ _i : Fin m, fixingNumber G k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle : paletteRadius G k L[i].1 ≤ fixingNumber G k :=
            paletteRadius_le_fixingNumber (has i)
          dsimp only [localPairCost, as]
          omega
      _ = m * fixingNumber G k := by simp
  have hle_rep : paletteWeakVillainy (repGraph m G) k ≤ m * fixingNumber G k :=
    paletteWeakVillainy_repGraph_le hc
  rw [weakDefectSeq_def]
  change m * fixingNumber G k - paletteWeakVillainy (repGraph m G) k ≤
    (L.map (localPairCost G k)).sum
  omega

/-- For every $m \ge 0$, `weakDefectSeq G k m` is attained by a zero-sum list of $m$ local pairs. -/
theorem exists_zeroSum_list_cost_eq_weakDefectSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hc : G.Colorable k) (m : ℕ) :
    ∃ L : List ((Fin k → ℕ) × (Fin k → ℕ)),
      L.length = m ∧ IsZeroSumPairList G k L ∧
      (L.map (localPairCost G k)).sum = weakDefectSeq G k m := by
  obtain ⟨p₀, hp₀⟩ := (feasibleProfilesOf_nonempty_iff (repGraph m G) k).mpr
    (repGraph_colorable hc)
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_mem_eq_sup' ⟨p₀, hp₀⟩
    (paletteRadius (repGraph m G) k)
  have hβ_eq : paletteRadius (repGraph m G) k p = paletteWeakVillainy (repGraph m G) k :=
    hp_max.symm.trans (Finset.sup'_eq_sup ⟨p₀, hp₀⟩ (paletteRadius (repGraph m G) k))
  obtain ⟨ps, hps_mem, hps_sum⟩ := (feasibleProfilesOf_repGraph G p).mp hp_mem
  have hp_all : p ∈ allProfiles (repGraph m G) k :=
    feasibleProfilesOf_subset_allProfiles (repGraph m G) k hp_mem
  obtain ⟨w₀, hw₀⟩ := wordClass_nonempty_of_mem_allProfiles hp_all
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_mem_eq_sup' ⟨w₀, hw₀⟩
    (minProperDist (repGraph m G) k)
  have hw_dist : minProperDist (repGraph m G) k w = paletteWeakVillainy (repGraph m G) k := by
    rw [← hβ_eq, ← hw_max]
    exact Finset.sup'_eq_sup ⟨w₀, hw₀⟩ (minProperDist (repGraph m G) k)
  let as : Fin m → Fin k → ℕ := fun i ↦ profile (fun v ↦ w (i, v))
  have has_mem : ∀ i : Fin m, as i ∈ allProfiles G k := fun i ↦
    (mem_allProfiles_iff_exists G k _).mpr ⟨_, rfl⟩
  have has_sum : ∑ i : Fin m, as i = ∑ i : Fin m, ps i := by
    rw [hps_sum, ← profile_repGraph w, (mem_wordClass_iff (repGraph m G) k p w).mp hw_mem]
  let L : List ((Fin k → ℕ) × (Fin k → ℕ)) := (List.finRange m).map fun i ↦ (as i, ps i)
  have hL_len : L.length = m := by simp [L]
  have hL_zero : IsZeroSumPairList G k L := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨has_mem i, hps_mem i⟩
    · have h1 : (L.map Prod.fst).sum = ∑ i : Fin m, as i := by
        simpa [L, Function.comp_def] using sum_finRange_map m as
      have h2 : (L.map Prod.snd).sum = ∑ i : Fin m, ps i := by
        simpa [L, Function.comp_def] using sum_finRange_map m ps
      rw [h1, h2, has_sum]
  have hrad_ge : paletteWeakVillainy (repGraph m G) k ≤
      ∑ i : Fin m, paletteRadius G k (as i) := by
    rw [← hw_dist, minProperDist_repGraph hc w]
    exact Finset.sum_le_sum fun i _ ↦ minProperDist_le_paletteRadius
  have hcost_fin : (L.map (localPairCost G k)).sum =
      ∑ i : Fin m, localPairCost G k (as i, ps i) := by
    simpa [L, Function.comp_def] using sum_finRange_map m fun i ↦ localPairCost G k (as i, ps i)
  have hcost_sum : (L.map (localPairCost G k)).sum + ∑ i : Fin m, paletteRadius G k (as i) =
      m * fixingNumber G k := by
    rw [hcost_fin, ← Finset.sum_add_distrib]
    calc ∑ i : Fin m, (localPairCost G k (as i, ps i) + paletteRadius G k (as i))
        = ∑ _i : Fin m, fixingNumber G k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle := paletteRadius_le_fixingNumber (has_mem i)
          dsimp only [localPairCost]
          omega
      _ = m * fixingNumber G k := by simp
  have hle := weakDefectSeq_le_sum_localPairCost hc hL_zero
  rw [hL_len] at hle
  rw [weakDefectSeq_def] at hle ⊢
  refine ⟨L, hL_len, hL_zero, by omega⟩

/-- A **primitive zero-sum block** is a nonempty zero-sum list of local pairs having no proper
nonempty zero-sum sub-multiset (`List.Subperm`). -/
def IsPrimitiveZeroSumBlock {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (B : List ((Fin k → ℕ) × (Fin k → ℕ))) : Prop :=
  IsZeroSumPairList G k B ∧ B ≠ [] ∧
    ∀ B' : List ((Fin k → ℕ) × (Fin k → ℕ)),
      B'.Subperm B → B' ≠ [] → IsZeroSumPairList G k B' → B'.length = B.length

private lemma exists_perm_of_perm_map {α β : Type*} {f : α → β} {l₁ : List α}
    {ws : List β} (h : ws.Perm (l₁.map f)) :
    ∃ l₂ : List α, l₂.Perm l₁ ∧ l₂.map f = ws := by
  generalize hys : l₁.map f = ys at h
  induction h generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons _ _ => simp at hys
  | @cons y ws' ys' hperm ih =>
    cases l₁ with
    | nil => simp at hys
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at hys
      rcases hys with ⟨rfl, rfl⟩
      obtain ⟨l₂, hl₂_perm, hl₂_map⟩ := ih rfl
      exact ⟨x :: l₂, hl₂_perm.cons x, by simp [hl₂_map]⟩
  | @swap y₁ y₂ zs =>
    cases l₁ with
    | nil => simp at hys
    | cons x₁ xs =>
      cases xs with
      | nil => simp at hys
      | cons x₂ xs' =>
        simp only [List.map_cons, List.cons.injEq] at hys
        rcases hys with ⟨rfl, rfl, rfl⟩
        exact ⟨x₂ :: x₁ :: xs', List.Perm.swap x₁ x₂ xs', by simp⟩
  | @trans ws₁ ws₂ ws₃ _ _ ih₁ ih₂ =>
    obtain ⟨l₂, hl₂_perm, hl₂_map⟩ := ih₂ hys
    obtain ⟨l₃, hl₃_perm, hl₃_map⟩ := ih₁ hl₂_map
    exact ⟨l₃, hl₃_perm.trans hl₂_perm, hl₃_map⟩

private lemma exists_subperm_of_subperm_map {α β : Type*} {f : α → β} {l : List α}
    {ws : List β} (h : ws.Subperm (l.map f)) :
    ∃ l' : List α, l'.Subperm l ∧ l'.map f = ws := by
  obtain ⟨ys, hperm, hsub⟩ := h
  obtain ⟨l₁, hsub₁, rfl⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨l₂, hperm₂, hmap₂⟩ := exists_perm_of_perm_map hperm.symm
  exact ⟨l₂, ⟨l₁, hperm₂.symm, hsub₁⟩, hmap₂⟩

/-- Every primitive zero-sum block has length at most $(2(k-1)|V(G)|+1)^{k-1}$. -/
theorem IsPrimitiveZeroSumBlock.length_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {B : List ((Fin k → ℕ) × (Fin k → ℕ))}
    (hB : IsPrimitiveZeroSumBlock G k B) :
    B.length ≤ (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1) := by
  have hvs := primitive_zero_sum_length_le (d := k - 1) (n := Fintype.card V)
    (B.map localPairDiff)
    (fun v hv j ↦ by
      obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hv
      exact abs_localPairDiff_le_card (hB.1.1 pair hpair) j)
    ((isZeroSumPairList_iff_localPairDiff_sum_eq_zero hk hB.1.1).mp hB.1)
    (fun ws hws_sub hws_ne hws_sum ↦ by
      obtain ⟨B', hB'_sub, hB'_map⟩ := exists_subperm_of_subperm_map hws_sub
      have hB'_ne : B' ≠ [] := fun hnil ↦ by subst hnil; exact hws_ne hB'_map.symm
      have hB'_loc : ∀ x ∈ B', IsLocalPair G k x := fun x hx ↦ hB.1.1 x (hB'_sub.subset hx)
      have hB'_zero : IsZeroSumPairList G k B' :=
        (isZeroSumPairList_iff_localPairDiff_sum_eq_zero hk hB'_loc).mpr
          ((congrArg List.sum hB'_map).trans hws_sum)
      rw [← hB'_map, List.length_map, hB.2.2 B' hB'_sub hB'_ne hB'_zero, List.length_map])
  simpa using hvs

private lemma exists_perm_append_of_sublist {α : Type*} {L₁ L₂ : List α} (h : L₁.Sublist L₂) :
    ∃ L_rem : List α, L₂.Perm (L₁ ++ L_rem) := by
  induction h with
  | slnil => exact ⟨[], List.Perm.refl []⟩
  | cons a _ ih =>
    obtain ⟨L_rem, hperm⟩ := ih
    exact ⟨a :: L_rem, (hperm.cons a).trans List.perm_middle.symm⟩
  | cons_cons a _ ih =>
    obtain ⟨L_rem, hperm⟩ := ih
    exact ⟨L_rem, hperm.cons a⟩

private lemma exists_perm_append_of_subperm {α : Type*} {L₁ L₂ : List α} (h : L₁.Subperm L₂) :
    ∃ L_rem : List α, L₂.Perm (L₁ ++ L_rem) := by
  obtain ⟨L', hperm, hsub⟩ := h
  obtain ⟨L_rem, hperm'⟩ := exists_perm_append_of_sublist hsub
  exact ⟨L_rem, hperm'.trans (hperm.append_right L_rem)⟩

/-- Every zero-sum list of local pairs decomposes into a permutation of a concatenation of
primitive zero-sum blocks. -/
theorem exists_primitive_block_decomposition {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    ∀ (n : ℕ) (L : List ((Fin k → ℕ) × (Fin k → ℕ))),
      L.length = n → IsZeroSumPairList G k L →
      ∃ blocks : List (List ((Fin k → ℕ) × (Fin k → ℕ))),
        (∀ B ∈ blocks, IsPrimitiveZeroSumBlock G k B) ∧ L.Perm blocks.flatten := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hz
    by_cases hL_nil : L = []
    · subst hL_nil; exact ⟨[], by simp, List.Perm.refl []⟩
    · have hex_len : ∃ ℓ : ℕ, ∃ B : List ((Fin k → ℕ) × (Fin k → ℕ)),
          B.Subperm L ∧ B ≠ [] ∧ IsZeroSumPairList G k B ∧ B.length = ℓ :=
        ⟨L.length, L, List.Subperm.refl L, hL_nil, hz, rfl⟩
      classical
      let ℓ_min := Nat.find hex_len
      obtain ⟨B, hB_sub, hB_ne, hB_zero, hB_len⟩ := Nat.find_spec hex_len
      have hB_prim : IsPrimitiveZeroSumBlock G k B := by
        refine ⟨hB_zero, hB_ne, fun B' hB'_sub hB'_ne hB'_zero ↦ ?_⟩
        have hle1 : B'.length ≤ B.length := hB'_sub.length_le
        have hle2 : ℓ_min ≤ B'.length := Nat.find_min' hex_len
          ⟨B', hB'_sub.trans hB_sub, hB'_ne, hB'_zero, rfl⟩
        omega
      obtain ⟨L_rem, hL_perm⟩ := exists_perm_append_of_subperm hB_sub
      have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB_ne
      have hrem_lt : L_rem.length < n := by
        have := hL_perm.length_eq
        simp only [List.length_append] at this
        omega
      have hrem_zero : IsZeroSumPairList G k L_rem := by
        refine ⟨fun x hx ↦ hz.1 x (hL_perm.symm.subset (List.mem_append_right B hx)), ?_⟩
        have hsum1 : (L.map Prod.fst).sum = (B.map Prod.fst).sum + (L_rem.map Prod.fst).sum := by
          rw [(hL_perm.map Prod.fst).sum_eq, List.map_append, List.sum_append]
        have hsum2 : (L.map Prod.snd).sum = (B.map Prod.snd).sum + (L_rem.map Prod.snd).sum := by
          rw [(hL_perm.map Prod.snd).sum_eq, List.map_append, List.sum_append]
        have htot := hz.2
        have hB_eq := hB_zero.2
        rw [hsum1, hsum2, hB_eq] at htot
        exact add_left_cancel htot
      obtain ⟨blocks', hblocks'_prim, hblocks'_perm⟩ := ih L_rem.length hrem_lt L_rem rfl hrem_zero
      refine ⟨B :: blocks', ?_, ?_⟩
      · intro X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact hB_prim
        · exact hblocks'_prim X hX'
      · simp only [List.flatten_cons]
        exact hL_perm.trans (hblocks'_perm.append_left B)

end DefectBlocks

/-! ### Effective weak repetition theorem (Theorem 4.6) -/

section EffectiveRepetition

/-- The effective weak repetition period
$h = \gcd\{1 \le \ell \le M : \beta_k(\ell G) = \ell F_k(G)\}$ where
$M = (2(k-1)|V(G)| + 1)^{k-1}$. -/
noncomputable def weakRepetitionPeriod {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
  ((Finset.Icc 1 M).filter fun ℓ ↦
    paletteWeakVillainy (repGraph ℓ G) k = ℓ * fixingNumber G k).gcd id

private noncomputable def minResidueDefect {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (r : Fin k) : ℕ :=
  let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
  let N := (k - 1) * M
  if h : ((Finset.range (N + 1)).filter fun m ↦ m % k = r.1).Nonempty then
    ((Finset.range (N + 1)).filter fun m ↦ m % k = r.1).inf' h (weakDefectSeq G k)
  else 0

private lemma sum_map_flatten_eq {α M : Type*} [AddCommMonoid M] (xss : List (List α))
    (f : α → M) :
    (xss.flatten.map f).sum = (xss.map fun xs ↦ (xs.map f).sum).sum := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private lemma exists_block_list_witness {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) (m : ℕ) :
    ∃ blocks : List (List ((Fin k → ℕ) × (Fin k → ℕ))),
      (∀ B ∈ blocks, IsPrimitiveZeroSumBlock G k B) ∧
      (blocks.map List.length).sum = m ∧
      (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum = weakDefectSeq G k m := by
  obtain ⟨L, hL_len, hL_zero, hL_cost⟩ := exists_zeroSum_list_cost_eq_weakDefectSeq hc m
  obtain ⟨blocks, hblocks_prim, hblocks_perm⟩ :=
    exists_primitive_block_decomposition L.length L rfl hL_zero
  refine ⟨blocks, hblocks_prim, ?_, ?_⟩
  · rw [← List.length_flatten, ← hblocks_perm.length_eq, hL_len]
  · rw [← sum_map_flatten_eq, ← (hblocks_perm.map (localPairCost G k)).sum_eq, hL_cost]

private lemma block_list_defect_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) {blocks : List (List ((Fin k → ℕ) × (Fin k → ℕ)))}
    (hblocks : ∀ B ∈ blocks, IsPrimitiveZeroSumBlock G k B) :
    weakDefectSeq G k (blocks.map List.length).sum ≤
      (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum := by
  have hzero : IsZeroSumPairList G k blocks.flatten := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨B, hB, hxB⟩ := List.mem_flatten.mp hx
      exact (hblocks B hB).1.1 x hxB
    · induction blocks with
      | nil => simp
      | cons B bs ih =>
        simp only [List.flatten_cons, List.map_append, List.sum_append]
        rw [(hblocks B List.mem_cons_self).1.2,
          ih (fun X hX ↦ hblocks X (List.mem_cons_of_mem _ hX))]
  have hle := weakDefectSeq_le_sum_localPairCost hc hzero
  rwa [List.length_flatten, sum_map_flatten_eq] at hle

private lemma exists_short_block_list {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) :
    ∀ (s : ℕ) (blocks : List (List ((Fin k → ℕ) × (Fin k → ℕ)))),
      blocks.length = s →
      (∀ B ∈ blocks, IsPrimitiveZeroSumBlock G k B) →
      ∃ blocks' : List (List ((Fin k → ℕ) × (Fin k → ℕ))),
        blocks'.length ≤ k - 1 ∧
        (∀ B ∈ blocks', IsPrimitiveZeroSumBlock G k B) ∧
        (blocks'.map List.length).sum % k = (blocks.map List.length).sum % k ∧
        (blocks'.map fun B ↦ (B.map (localPairCost G k)).sum).sum ≤
          (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro blocks hlen hblocks
    by_cases hs_le : s ≤ k - 1
    · exact ⟨blocks, hlen ▸ hs_le, hblocks, rfl, le_rfl⟩
    · push Not at hs_le
      have hk_pos : 0 < k := by omega
      let prefMod : Fin (s + 1) → Fin k := fun i ↦
        ⟨((blocks.take i.1).map List.length).sum % k, Nat.mod_lt _ hk_pos⟩
      have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (s + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt prefMod hcard_lt
      have hval_ne : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
      suffices hcut : ∀ a b : Fin (s + 1), a.1 < b.1 → prefMod a = prefMod b →
          ∃ blocks' : List (List ((Fin k → ℕ) × (Fin k → ℕ))),
            blocks'.length ≤ k - 1 ∧
            (∀ B ∈ blocks', IsPrimitiveZeroSumBlock G k B) ∧
            (blocks'.map List.length).sum % k = (blocks.map List.length).sum % k ∧
            (blocks'.map fun B ↦ (B.map (localPairCost G k)).sum).sum ≤
              (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum by
        rcases lt_or_gt_of_ne hval_ne with h1 | h2
        · exact hcut i₁ i₂ h1 heq
        · exact hcut i₂ i₁ h2 heq.symm
      intro a b hab hab_eq
      let blocks' := blocks.take a.1 ++ blocks.drop b.1
      let mid := (blocks.drop a.1).take (b.1 - a.1)
      have hdecom : blocks = blocks.take a.1 ++ (mid ++ blocks.drop b.1) := by
        have h1 := List.take_append_drop a.1 blocks
        have h2 := List.take_append_drop (b.1 - a.1) (blocks.drop a.1)
        have h3 : (blocks.drop a.1).drop (b.1 - a.1) = blocks.drop b.1 := by
          rw [List.drop_drop]; congr 1; omega
        rw [h3] at h2
        exact h1.symm.trans (by rw [h2])
      have hperm : blocks.Perm (blocks' ++ mid) := by
        rw [hdecom]
        exact (List.Perm.append_left _ List.perm_append_comm).trans
          (List.append_assoc _ _ _ ▸ .refl _)
      have hmid_len : mid.length = b.1 - a.1 := by
        dsimp only [mid]; rw [List.length_take, List.length_drop, hlen]; omega
      have hlen_lt : blocks'.length < s := by
        have htot := hperm.length_eq; simp only [List.length_append] at htot; omega
      have hblocks'_prim : ∀ B ∈ blocks', IsPrimitiveZeroSumBlock G k B :=
        fun B hB ↦ hblocks B (hperm.symm.subset (List.mem_append_left mid hB))
      have htake_b : blocks.take b.1 = blocks.take a.1 ++ mid := by
        rw [← List.take_append_drop a.1 (blocks.take b.1), List.take_take,
          Nat.min_eq_left hab.le, List.drop_take]
      have hmod_mid : (mid.map List.length).sum % k = 0 := by
        have hmod_eq : ((blocks.take a.1).map List.length).sum % k =
            ((blocks.take b.1).map List.length).sum % k := congrArg Fin.val hab_eq
        rw [htake_b, List.map_append, List.sum_append, Nat.add_mod] at hmod_eq
        set x := ((blocks.take a.1).map List.length).sum % k
        set y := (mid.map List.length).sum % k
        have hx : x < k := Nat.mod_lt _ hk_pos
        have hy : y < k := Nat.mod_lt _ hk_pos
        by_cases hxy : x + y < k
        · rw [Nat.mod_eq_of_lt hxy] at hmod_eq; omega
        · have hsub : (x + y) % k = x + y - k := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmod_eq; omega
      have hlen_sum_mod :
          (blocks'.map List.length).sum % k = (blocks.map List.length).sum % k := by
        rw [(hperm.map List.length).sum_eq]
        conv_rhs =>
          rw [List.map_append, List.sum_append, Nat.add_mod, hmod_mid, Nat.add_zero, Nat.mod_mod]
      have hcost_le : (blocks'.map fun B ↦ (B.map (localPairCost G k)).sum).sum ≤
          (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum := by
        have h1 := (hperm.map fun B ↦ (B.map (localPairCost G k)).sum).sum_eq
        simp only [List.map_append, List.sum_append] at h1; omega
      obtain ⟨blocks'', hlen'', hprim'', hmod'', hcost''⟩ :=
        ih blocks'.length hlen_lt blocks' rfl hblocks'_prim
      exact ⟨blocks'', hlen'', hprim'', hmod''.trans hlen_sum_mod, hcost''.trans hcost_le⟩

private lemma exists_witness_le_N {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hc : G.Colorable k) (m : ℕ) :
    let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
    let N := (k - 1) * M
    ∃ m' : ℕ, m' ≤ N ∧ m' % k = m % k ∧ weakDefectSeq G k m' ≤ weakDefectSeq G k m := by
  intro M N
  obtain ⟨blocks, hblocks_prim, hblocks_len, hblocks_cost⟩ := exists_block_list_witness hc m
  obtain ⟨blocks', hlen', hprim', hmod', hcost'⟩ :=
    exists_short_block_list hk blocks.length blocks rfl hblocks_prim
  let m' := (blocks'.map List.length).sum
  have hm'_le : m' ≤ N := by
    calc m' ≤ (blocks'.map fun _ ↦ M).sum :=
          List.sum_le_sum fun B hB ↦ (hprim' B hB).length_le (by omega)
      _ = blocks'.length * M := by simp
      _ ≤ (k - 1) * M := Nat.mul_le_mul_right M hlen'
  have hm'_defect : weakDefectSeq G k m' ≤ weakDefectSeq G k m := by
    calc weakDefectSeq G k m' ≤ (blocks'.map fun B ↦ (B.map (localPairCost G k)).sum).sum :=
          block_list_defect_le hc hprim'
      _ ≤ (blocks.map fun B ↦ (B.map (localPairCost G k)).sum).sum := hcost'
      _ = weakDefectSeq G k m := hblocks_cost
  exact ⟨m', hm'_le, by simpa [m', hblocks_len] using hmod', hm'_defect⟩

private lemma minResidueDefect_le_weakDefectSeq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hc : G.Colorable k) (m : ℕ) :
    minResidueDefect G k ⟨m % k, Nat.mod_lt m (by omega)⟩ ≤ weakDefectSeq G k m := by
  let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
  let N := (k - 1) * M
  obtain ⟨m', hm'_le, hm'_mod, hm'_def⟩ := exists_witness_le_N hk hc m
  have hmem : m' ∈ (Finset.range (N + 1)).filter fun x ↦ x % k = m % k :=
    mem_filter.mpr ⟨mem_range.mpr (by dsimp only [M, N] at hm'_le ⊢; omega), hm'_mod⟩
  have hne : ((Finset.range (N + 1)).filter fun x ↦ x % k = m % k).Nonempty := ⟨m', hmem⟩
  dsimp only [minResidueDefect]
  split_ifs with h
  · exact (Finset.inf'_le (weakDefectSeq G k) hmem).trans hm'_def
  · exact absurd hne h

private lemma exists_minResidueDefect_witness {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) (r : Fin k) :
    let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
    let N := (k - 1) * M
    ∃ m_r : ℕ, m_r ≤ N ∧ m_r % k = r.1 ∧ weakDefectSeq G k m_r = minResidueDefect G k r := by
  intro M N
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hN_ge : r.1 ≤ N := by
    have hr_le : r.1 ≤ k - 1 := by have := r.2; omega
    calc r.1 ≤ k - 1 := hr_le
      _ = (k - 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (k - 1) * M := Nat.mul_le_mul_left _ hM_pos
  let S := (Finset.range (N + 1)).filter fun x ↦ x % k = r.1
  have hS_ne : S.Nonempty := ⟨r.1, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.mod_eq_of_lt r.2⟩⟩
  obtain ⟨m_r, hm_r_mem, hm_r_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (weakDefectSeq G k)
  rcases mem_filter.mp hm_r_mem with ⟨hm_r_range, hm_r_mod⟩
  have hdef : minResidueDefect G k r = S.inf' hS_ne (weakDefectSeq G k) := by
    dsimp only [minResidueDefect]
    split_ifs with h
    · rfl
    · exact absurd hS_ne h
  exact ⟨m_r, by have := mem_range.mp hm_r_range; omega, hm_r_mod, hm_r_eq.symm.trans hdef.symm⟩

private lemma weakDefectSeq_eq_minResidueDefect_of_ge_N {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hc : G.Colorable k) (m : ℕ)
    (hm : (k - 1) * ((2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)) ≤ m) :
    weakDefectSeq G k m = minResidueDefect G k ⟨m % k, Nat.mod_lt m (by omega)⟩ := by
  apply le_antisymm
  · obtain ⟨m_r, hm_r_le, hm_r_mod, hm_r_eq⟩ :=
      exists_minResidueDefect_witness G hk ⟨m % k, Nat.mod_lt m (by omega)⟩
    have hm_r_le_m : m_r ≤ m := hm_r_le.trans hm
    have hdvd : k ∣ (m - m_r) :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm_r_mod.symm)
    have hsplit : m = m_r + (m - m_r) := (Nat.add_sub_of_le hm_r_le_m).symm
    calc weakDefectSeq G k m
        = weakDefectSeq G k (m_r + (m - m_r)) := by rw [← hsplit]
      _ ≤ weakDefectSeq G k m_r + weakDefectSeq G k (m - m_r) := weakDefectSeq_add_le hc _ _
      _ = minResidueDefect G k ⟨m % k, Nat.mod_lt m (by omega)⟩ + 0 := by
          rw [hm_r_eq, weakDefectSeq_eq_zero_of_dvd (by omega) hdvd hc]
      _ = minResidueDefect G k ⟨m % k, Nat.mod_lt m (by omega)⟩ := Nat.add_zero _
  · exact minResidueDefect_le_weakDefectSeq hk hc m

private lemma finset_gcd_eq_int_sum (s : Finset ℕ) :
    ∃ z : ℕ → ℤ, ((s.gcd id : ℕ) : ℤ) = ∑ x ∈ s, z x * (x : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    let g : ℕ := s.gcd id
    have hbez : (Nat.gcd a g : ℤ) = (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g :=
      Nat.gcd_eq_gcd_ab a g
    let A := Nat.gcdA a g
    let B := Nat.gcdB a g
    refine ⟨fun x ↦ if x = a then A else B * z x, ?_⟩
    rw [Finset.gcd_insert, id_eq, Finset.sum_insert ha]
    dsimp only
    split_ifs with h
    · change (Nat.gcd a g : ℤ) = _
      have hsum_rest : ∑ x ∈ s, (if x = a then A else B * z x) * (x : ℤ) =
          B * ∑ x ∈ s, z x * (x : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun hxa ↦ ha (hxa ▸ hx)
        split_ifs with hxa
        · exact absurd hxa hne
        · ring
      rw [hsum_rest, ← hz]
      dsimp only [A, B]; linarith
    · exact absurd rfl h

private lemma weakDefectSeq_nsmul_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) {ℓ : ℕ} (hℓ : weakDefectSeq G k ℓ = 0) (c : ℕ) :
    weakDefectSeq G k (c * ℓ) = 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul]
    have hle := weakDefectSeq_add_le hc (c * ℓ) ℓ
    omega

/-- **Theorem 4.6** ( /
): for a $k$-colorable graph $G$ with $k \ge 2$, setting
$F = F_k(G)$, $\varepsilon = F_k(G) - \beta_k(G)$, $M = (2(k-1)|V(G)|+1)^{k-1}$,
$N = (k-1)M$, and $h = \gcd\{1 \le \ell \le M : \beta_k(\ell G) = \ell F\}$:
1. $h \mid k$ and $1 \le h$;
2. there exist coefficients $c : \mathrm{Fin}\, h \to \mathbb N$ with $c_0 = 0$,
   $1 \le c_r \le r \varepsilon$ for $r \ne 0$, and
   $\beta_k(mG) = m F - c_{m \bmod h}$ for all $m \ge N$;
3. $h$ is the least positive eventual period of $d_m = m F - \beta_k(mG)$;
4. for $m \ge N$, $\beta_k(mG) = m F \iff h \mid m$;
5. $h$ divides every $\ell \ge 1$ with $\beta_k(\ell G) = \ell F$, and every common divisor of
   all such $\ell \ge 1$ divides $h$. -/
theorem effective_weak_repetition {k : ℕ} (hk : 2 ≤ k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable k) :
    let F := fixingNumber G k
    let ε := F - paletteWeakVillainy G k
    let M := (2 * (k - 1) * Fintype.card V + 1) ^ (k - 1)
    let N := (k - 1) * M
    let h := weakRepetitionPeriod G k
    h ∣ k ∧
    ∃ hh : 1 ≤ h,
      (∃ c : Fin h → ℕ,
        c ⟨0, hh⟩ = 0 ∧
        (∀ r : Fin h, r.1 ≠ 0 → 1 ≤ c r ∧ c r ≤ r.1 * ε) ∧
        (∀ m : ℕ, N ≤ m →
          paletteWeakVillainy (repGraph m G) k = m * F - c ⟨m % h, Nat.mod_lt m hh⟩)) ∧
      (∀ m : ℕ, N ≤ m → weakDefectSeq G k (m + h) = weakDefectSeq G k m) ∧
      (∀ t : ℕ, 1 ≤ t →
        ((∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → weakDefectSeq G k (m + t) = weakDefectSeq G k m) ↔
          h ∣ t)) ∧
      (∀ m : ℕ, N ≤ m → (paletteWeakVillainy (repGraph m G) k = m * F ↔ h ∣ m)) ∧
      (∀ d : ℕ, (∀ ℓ : ℕ, 1 ≤ ℓ → paletteWeakVillainy (repGraph ℓ G) k = ℓ * F → d ∣ ℓ) ↔
        d ∣ h) := by
  intro F ε M N h
  have hk_pos : 0 < k := by omega
  let S_zero : Finset ℕ := (Finset.Icc 1 M).filter fun ℓ ↦
    paletteWeakVillainy (repGraph ℓ G) k = ℓ * F
  have hh_def : h = S_zero.gcd id := rfl
  have hzero_iff_defect : ∀ ℓ : ℕ,
      paletteWeakVillainy (repGraph ℓ G) k = ℓ * F ↔ weakDefectSeq G k ℓ = 0 := by
    intro ℓ
    have hle := paletteWeakVillainy_repGraph_le (m := ℓ) hc
    rw [weakDefectSeq_def]
    dsimp only [F]
    omega
  have hh_dvd_of_defect_zero : ∀ ℓ : ℕ, 1 ≤ ℓ → weakDefectSeq G k ℓ = 0 → h ∣ ℓ := by
    intro ℓ hℓ_pos hℓ_def
    obtain ⟨blocks, hblocks_prim, hblocks_len, hblocks_cost⟩ := exists_block_list_witness hc ℓ
    rw [hℓ_def] at hblocks_cost
    have hblock_dvd : ∀ B ∈ blocks, h ∣ B.length := by
      intro B hB
      have hB_prim := hblocks_prim B hB
      have hB_pos : 1 ≤ B.length := List.length_pos_of_ne_nil hB_prim.2.1
      have hB_le_M : B.length ≤ M := hB_prim.length_le (by omega)
      have hB_cost_zero : (B.map (localPairCost G k)).sum = 0 := by
        have hle : (B.map (localPairCost G k)).sum ≤
            (blocks.map fun X ↦ (X.map (localPairCost G k)).sum).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨B, hB, rfl⟩)
        omega
      have hB_def_zero : weakDefectSeq G k B.length = 0 := by
        have hle := weakDefectSeq_le_sum_localPairCost hc hB_prim.1
        omega
      have hB_mem : B.length ∈ S_zero :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hB_pos, hB_le_M⟩, (hzero_iff_defect B.length).mpr hB_def_zero⟩
      exact Finset.gcd_dvd hB_mem
    rw [← hblocks_len]
    clear hblocks_prim hblocks_len hblocks_cost hℓ_pos hℓ_def
    induction blocks with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact dvd_add (hblock_dvd B List.mem_cons_self)
        (ih fun X hX ↦ hblock_dvd X (List.mem_cons_of_mem _ hX))
  have hh_dvd_k : h ∣ k :=
    hh_dvd_of_defect_zero k (by omega) (weakDefectSeq_eq_zero_of_dvd (by omega) (dvd_refl k) hc)
  have hh_pos : 1 ≤ h := Nat.pos_of_dvd_of_pos hh_dvd_k hk_pos
  have hh_le_k : h ≤ k := Nat.le_of_dvd hk_pos hh_dvd_k
  obtain ⟨M_h, hMh_mod, hMh_def⟩ : ∃ M_h : ℕ, M_h % k = h % k ∧ weakDefectSeq G k M_h = 0 := by
    obtain ⟨z, hz⟩ := finset_gcd_eq_int_sum S_zero
    let coeff : ℕ → ℕ := fun ℓ ↦ (z ℓ + (k : ℤ) * |z ℓ|).toNat
    have hcoeff_cast : ∀ ℓ : ℕ, (coeff ℓ : ℤ) = z ℓ + (k : ℤ) * |z ℓ| := fun ℓ ↦ by
      dsimp only [coeff]
      refine Int.toNat_of_nonneg ?_
      have habs : -z ℓ ≤ |z ℓ| := neg_le_abs (z ℓ)
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_pos
      nlinarith [abs_nonneg (z ℓ)]
    let M_h := ∑ ℓ ∈ S_zero, coeff ℓ * ℓ
    have hmod_int : (M_h : ℤ) % (k : ℤ) = (h : ℤ) % (k : ℤ) := by
      have hdiff : (M_h : ℤ) - (h : ℤ) = (k : ℤ) * ∑ ℓ ∈ S_zero, |z ℓ| * (ℓ : ℤ) := by
        rw [hh_def, hz]
        push_cast [M_h]
        have hsub : ∑ ℓ ∈ S_zero, ((coeff ℓ : ℤ) * (ℓ : ℤ) - z ℓ * (ℓ : ℤ)) =
            ∑ ℓ ∈ S_zero, (coeff ℓ : ℤ) * (ℓ : ℤ) - ∑ ℓ ∈ S_zero, z ℓ * (ℓ : ℤ) :=
          Finset.sum_sub_distrib (fun ℓ ↦ (coeff ℓ : ℤ) * (ℓ : ℤ)) (fun ℓ ↦ z ℓ * (ℓ : ℤ))
        calc ∑ ℓ ∈ S_zero, (coeff ℓ : ℤ) * (ℓ : ℤ) - ∑ ℓ ∈ S_zero, z ℓ * (ℓ : ℤ)
            = ∑ ℓ ∈ S_zero, ((coeff ℓ : ℤ) * (ℓ : ℤ) - z ℓ * (ℓ : ℤ)) := hsub.symm
          _ = ∑ ℓ ∈ S_zero, (k : ℤ) * (|z ℓ| * (ℓ : ℤ)) := Finset.sum_congr rfl fun ℓ _ ↦ by
              rw [hcoeff_cast ℓ]; ring
          _ = (k : ℤ) * ∑ ℓ ∈ S_zero, |z ℓ| * (ℓ : ℤ) := (Finset.mul_sum _ _ _).symm
      have heq : (M_h : ℤ) = (h : ℤ) + (k : ℤ) * ∑ ℓ ∈ S_zero, |z ℓ| * (ℓ : ℤ) := by linarith
      rw [heq, Int.add_mul_emod_self_left]
    have hMh_mod_nat : M_h % k = h % k := by exact_mod_cast hmod_int
    have hMh_def_zero : weakDefectSeq G k M_h = 0 := by
      have hS_all : ∀ x ∈ S_zero, weakDefectSeq G k x = 0 :=
        fun x hx ↦ (hzero_iff_defect x).mp (mem_filter.mp hx).2
      dsimp only [M_h]
      generalize S_zero = S at hS_all ⊢
      revert hS_all
      induction S using Finset.induction with
      | empty => intro _; simp
      | @insert ℓ s hℓ ih =>
        intro hS_all
        rw [Finset.sum_insert hℓ]
        have hℓ_def : weakDefectSeq G k ℓ = 0 := hS_all ℓ (Finset.mem_insert_self ℓ s)
        have ih' : weakDefectSeq G k (∑ x ∈ s, coeff x * x) = 0 :=
          ih (fun x hx ↦ hS_all x (Finset.mem_insert_of_mem hx))
        have hle := weakDefectSeq_add_le hc (coeff ℓ * ℓ) (∑ x ∈ s, coeff x * x)
        rw [weakDefectSeq_nsmul_eq_zero hc hℓ_def (coeff ℓ), ih'] at hle
        omega
    exact ⟨M_h, hMh_mod_nat, hMh_def_zero⟩
  let a : Fin k → ℕ := minResidueDefect G k
  have ha_step : ∀ x : ℕ,
      a ⟨(x + h) % k, Nat.mod_lt _ hk_pos⟩ ≤ a ⟨x % k, Nat.mod_lt _ hk_pos⟩ := by
    intro x
    obtain ⟨m_x, _, hmx_mod, hmx_eq⟩ :=
      exists_minResidueDefect_witness G hk ⟨x % k, Nat.mod_lt _ hk_pos⟩
    have hmod_eq : (m_x + M_h) % k = (x + h) % k := by
      rw [Nat.add_mod, hmx_mod, hMh_mod, ← Nat.add_mod]
    calc a ⟨(x + h) % k, Nat.mod_lt _ hk_pos⟩
        = a ⟨(m_x + M_h) % k, Nat.mod_lt _ hk_pos⟩ := by
          congr 1; exact Fin.ext hmod_eq.symm
      _ ≤ weakDefectSeq G k (m_x + M_h) := minResidueDefect_le_weakDefectSeq hk hc _
      _ ≤ weakDefectSeq G k m_x + weakDefectSeq G k M_h := weakDefectSeq_add_le hc m_x M_h
      _ = a ⟨x % k, Nat.mod_lt _ hk_pos⟩ := by rw [hmx_eq, hMh_def, Nat.add_zero]
  have ha_mul_step : ∀ (q x : ℕ),
      a ⟨(x + q * h) % k, Nat.mod_lt _ hk_pos⟩ ≤ a ⟨x % k, Nat.mod_lt _ hk_pos⟩ := by
    intro q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      have hrew : x + (q + 1) * h = (x + q * h) + h := by ring
      rw [hrew]
      exact (ha_step (x + q * h)).trans (ih x)
  have ha_periodic : ∀ x : ℕ,
      a ⟨(x + h) % k, Nat.mod_lt _ hk_pos⟩ = a ⟨x % k, Nat.mod_lt _ hk_pos⟩ := by
    intro x
    apply le_antisymm (ha_step x)
    have hmod_back : ((x + h) + (k - 1) * h) % k = x % k := by
      have heq : (x + h) + (k - 1) * h = x + h * k := by
        calc (x + h) + (k - 1) * h = x + (1 + (k - 1)) * h := by ring
          _ = x + k * h := by congr 2; omega
          _ = x + h * k := by ring
      rw [heq, Nat.add_mul_mod_self_right]
    calc a ⟨x % k, Nat.mod_lt _ hk_pos⟩
        = a ⟨((x + h) + (k - 1) * h) % k, Nat.mod_lt _ hk_pos⟩ := by
          congr 1; exact Fin.ext hmod_back.symm
      _ ≤ a ⟨(x + h) % k, Nat.mod_lt _ hk_pos⟩ := ha_mul_step (k - 1) (x + h)
  have ha_mod_h : ∀ x : ℕ,
      a ⟨x % k, Nat.mod_lt _ hk_pos⟩ = a ⟨x % h, lt_of_lt_of_le (Nat.mod_lt x hh_pos) hh_le_k⟩ := by
    intro x
    have hmod_mod : (x % k) % h = x % h := Nat.mod_mod_of_dvd x hh_dvd_k
    have hdiv : x % k = (x % h) + ((x % k) / h) * h := by
      have hdm := Nat.div_add_mod (x % k) h
      rw [hmod_mod, Nat.mul_comm] at hdm
      linarith
    have h1 : a ⟨x % k, Nat.mod_lt _ hk_pos⟩ =
        a ⟨((x % h) + ((x % k) / h) * h) % k, Nat.mod_lt _ hk_pos⟩ := by
      congr 1
      refine Fin.ext ?_
      change x % k = ((x % h) + ((x % k) / h) * h) % k
      rw [← hdiv, Nat.mod_eq_of_lt (Nat.mod_lt x hk_pos)]
    rw [h1]
    generalize (x % k) / h = q
    induction q with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt x hh_pos) hh_le_k))
    | succ q ih =>
      have hrew : (x % h) + (q + 1) * h = ((x % h) + q * h) + h := by ring
      rw [hrew, ha_periodic, ih]
  have ha_zero_iff : ∀ r : Fin k, a r = 0 ↔ h ∣ r.1 := by
    intro r
    constructor
    · intro har
      obtain ⟨m_r, _, hmr_mod, hmr_eq⟩ := exists_minResidueDefect_witness G hk r
      change minResidueDefect G k r = 0 at har
      rw [har] at hmr_eq
      by_cases hmr_zero : m_r = 0
      · subst hmr_zero
        simp only [Nat.zero_mod] at hmr_mod
        rw [← hmr_mod]; exact dvd_zero h
      · have hdvd_mr : h ∣ m_r := hh_dvd_of_defect_zero m_r (by omega) hmr_eq
        have hdm := Nat.div_add_mod m_r k
        rw [hmr_mod] at hdm
        exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hh_dvd_k _)).mpr (hdm ▸ hdvd_mr)
    · rintro ⟨q, hq⟩
      have h1 : a r = a ⟨r.1 % k, Nat.mod_lt r.1 hk_pos⟩ := by
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt r.2).symm
      rw [h1, ha_mod_h]
      have h2 : a ⟨r.1 % h, lt_of_lt_of_le (Nat.mod_lt r.1 hh_pos) hh_le_k⟩ =
          a ⟨(h * q) % h, lt_of_lt_of_le (Nat.mod_lt (h * q) hh_pos) hh_le_k⟩ := by
        congr 1; exact Fin.ext (by rw [hq])
      have h3 : a ⟨(h * q) % h, lt_of_lt_of_le (Nat.mod_lt (h * q) hh_pos) hh_le_k⟩ =
          a ⟨0, hk_pos⟩ := by
        congr 1; exact Fin.ext (Nat.mul_mod_right h q)
      rw [h2, h3]
      have h0 : a ⟨0, hk_pos⟩ ≤ weakDefectSeq G k 0 := by
        simpa using minResidueDefect_le_weakDefectSeq hk hc 0
      rw [weakDefectSeq_zero] at h0
      exact Nat.eq_zero_of_le_zero h0
  let c : Fin h → ℕ := fun r ↦ a ⟨r.1, lt_of_lt_of_le r.2 hh_le_k⟩
  have hc_zero : c ⟨0, hh_pos⟩ = 0 := (ha_zero_iff ⟨0, hk_pos⟩).mpr (dvd_zero h)
  have hc_bounds : ∀ r : Fin h, r.1 ≠ 0 → 1 ≤ c r ∧ c r ≤ r.1 * ε := by
    intro r hr_ne
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hc0 : c r = 0 := Nat.eq_zero_of_not_pos hlt
      have hdvd : h ∣ r.1 := (ha_zero_iff ⟨r.1, lt_of_lt_of_le r.2 hh_le_k⟩).mp hc0
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := r.2
      omega
    · have hr_lt_k : r.1 < k := lt_of_lt_of_le r.2 hh_le_k
      have h1 : c r = a ⟨r.1 % k, Nat.mod_lt r.1 hk_pos⟩ := by
        dsimp only [c]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hr_lt_k).symm
      rw [h1]
      have hle_def : a ⟨r.1 % k, Nat.mod_lt r.1 hk_pos⟩ ≤ weakDefectSeq G k r.1 :=
        minResidueDefect_le_weakDefectSeq hk hc r.1
      obtain ⟨_, hrep_bound⟩ := paletteWeakVillainy_repGraph_bounds (q := 0) (r := r.1)
        (by omega) hr_lt_k hc
      rw [Nat.zero_mul, Nat.zero_add] at hrep_bound
      have hβF : paletteWeakVillainy G k ≤ F := paletteWeakVillainy_le_fixingNumber G k
      have hle_rep : paletteWeakVillainy (repGraph r.1 G) k ≤ r.1 * F :=
        paletteWeakVillainy_repGraph_le hc
      have hdef_le : weakDefectSeq G k r.1 ≤ r.1 * ε := by
        rw [weakDefectSeq_def]
        dsimp only [F, ε] at hrep_bound hβF hle_rep ⊢
        zify [hβF, hle_rep] at hrep_bound ⊢
        nlinarith
      exact hle_def.trans hdef_le
  have hdef_periodic : ∀ m : ℕ, N ≤ m →
      weakDefectSeq G k m = c ⟨m % h, Nat.mod_lt m hh_pos⟩ := by
    intro m hm
    rw [weakDefectSeq_eq_minResidueDefect_of_ge_N hk hc m hm]
    change a ⟨m % k, Nat.mod_lt m hk_pos⟩ = c ⟨m % h, Nat.mod_lt m hh_pos⟩
    rw [ha_mod_h]
  have hβ_periodic : ∀ m : ℕ, N ≤ m →
      paletteWeakVillainy (repGraph m G) k = m * F - c ⟨m % h, Nat.mod_lt m hh_pos⟩ := by
    intro m hm
    have hdef := hdef_periodic m hm
    have hle := paletteWeakVillainy_repGraph_le (m := m) hc
    rw [weakDefectSeq_def] at hdef
    dsimp only [F] at hdef hle ⊢
    omega
  refine ⟨hh_dvd_k, hh_pos, ⟨c, hc_zero, hc_bounds, hβ_periodic⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [hdef_periodic (m + h) (by omega), hdef_periodic m hm]
    congr 1; exact Fin.ext (Nat.add_mod_right m h)
  · intro t ht
    constructor
    · rintro ⟨N₀, hper⟩
      let m₀ := (max N N₀ + 1) * k
      have hm₀_ge_N : N ≤ m₀ :=
        le_trans (by omega) (Nat.mul_le_mul_left (max N N₀ + 1) hk_pos)
      have hm₀_ge_N₀ : N₀ ≤ m₀ :=
        le_trans (by omega) (Nat.mul_le_mul_left (max N N₀ + 1) hk_pos)
      have hm₀_dvd_h : h ∣ m₀ := dvd_trans hh_dvd_k (dvd_mul_left k _)
      have hdef_m₀ : weakDefectSeq G k m₀ = 0 := by
        rw [hdef_periodic m₀ hm₀_ge_N]
        have hidx : (⟨m₀ % h, Nat.mod_lt m₀ hh_pos⟩ : Fin h) = ⟨0, hh_pos⟩ :=
          Fin.ext (Nat.mod_eq_zero_of_dvd hm₀_dvd_h)
        rw [hidx, hc_zero]
      have hdef_m₀t : weakDefectSeq G k (m₀ + t) = 0 := by rw [hper m₀ hm₀_ge_N₀, hdef_m₀]
      rw [hdef_periodic (m₀ + t) (by omega)] at hdef_m₀t
      by_contra hnot_dvd
      have hmod_ne : (m₀ + t) % h ≠ 0 := fun h0 ↦
        hnot_dvd ((Nat.dvd_add_iff_right hm₀_dvd_h).mpr (Nat.dvd_of_mod_eq_zero h0))
      have hge1 := (hc_bounds ⟨(m₀ + t) % h, Nat.mod_lt _ hh_pos⟩ hmod_ne).1
      omega
    · rintro ⟨q, rfl⟩
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [hdef_periodic (m + h * q) (by omega), hdef_periodic m hm]
      congr 1; exact Fin.ext (Nat.add_mul_mod_self_left m h q)
  · intro m hm
    rw [hzero_iff_defect m, hdef_periodic m hm]
    constructor
    · intro hc0
      by_contra hnot_dvd
      have hmod_ne : m % h ≠ 0 := fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
      have hge1 := (hc_bounds ⟨m % h, Nat.mod_lt m hh_pos⟩ hmod_ne).1
      omega
    · intro hdvd
      have hidx : (⟨m % h, Nat.mod_lt m hh_pos⟩ : Fin h) = ⟨0, hh_pos⟩ :=
        Fin.ext (Nat.mod_eq_zero_of_dvd hdvd)
      rw [hidx, hc_zero]
  · intro d
    constructor
    · intro hd
      rw [hh_def]
      refine Finset.dvd_gcd fun ℓ hℓ ↦ ?_
      rcases mem_filter.mp hℓ with ⟨hIcc, hℓ_eq⟩
      exact hd ℓ (mem_Icc.mp hIcc).1 hℓ_eq
    · intro hdh ℓ hℓ_pos hℓ_eq
      exact dvd_trans hdh (hh_dvd_of_defect_zero ℓ hℓ_pos ((hzero_iff_defect ℓ).mp hℓ_eq))

/-- Remark after Theorem 4.6: when $k = 1$, a $1$-colorable graph is edgeless and
$F_1(G) = \beta_1(mG) = 0$ for all $m \ge 0$. -/
theorem fixingNumber_one_and_paletteWeakVillainy_repGraph_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : G.Colorable 1) (m : ℕ) :
    fixingNumber G 1 = 0 ∧ paletteWeakVillainy (repGraph m G) 1 = 0 := by
  have hF : fixingNumber G 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun a _ ↦ Finset.sup_le fun w _ ↦ ?_
    obtain ⟨y⟩ := hc
    have hwy : w = y := funext fun v ↦ Subsingleton.elim (w v) (y v)
    calc minProperDist G 1 w ≤ hammingDist w y := minProperDist_le w y
      _ = 0 := by simp [hwy]
  have hβ : paletteWeakVillainy (repGraph m G) 1 = 0 := by
    have hle := paletteWeakVillainy_repGraph_le (m := m) hc
    rw [hF, Nat.mul_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  exact ⟨hF, hβ⟩

end EffectiveRepetition

end Papers.arxiv_2610_13556
