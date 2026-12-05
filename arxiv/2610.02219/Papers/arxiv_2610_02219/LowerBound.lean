module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.IntegratedInformation
public import Papers.arxiv_2610_02219.CycleSubstrate
public import Papers.arxiv_2610_02219.ArcDistinctions

/-!
# Quadratic-Exponent Lower Bound on System Integrated Information

Formalization of Section 7 (`lem:family` and `thm:lower`) of A. Mayeux, *Existence of an infinite
family of substrates satisfying all the postulates of integrated information theory, exclusion
included, with arbitrarily large integrated information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.le_phiMax_circNet_of_statedUnit_family`: Specialization of the
  common-stated-unit lower bound (`lem:family`) to `circNet N` on `Finset.univ` at `allOnes N`.
- `Papers.arxiv_2610_02219.liftUniv`: Embedding of subsets of `ZMod N` into subsets of
  `(Finset.univ : Finset (ZMod N))`.
- `Papers.arxiv_2610_02219.arcThroughZero`: Lifted contiguous cyclic arc through `0` indexed by
  `(s, e) ∈ Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2)`.
- `Papers.arxiv_2610_02219.arcFamilyThroughZero`: Family of lifted arcs through `0` of
  cardinality `(N / 2 - 1) * (N - N / 2 - 1) ≥ N ^ 2 / 8` for `N ≥ 8`.
- `Papers.arxiv_2610_02219.card_distinctionSupport_le_two_mul`: Upper bound `≤ 2 * N` on the
  cardinality of the distinction support of any congruent maximizing pair on `Finset.univ`.
- `Papers.arxiv_2610_02219.two_pow_sq_le_PhiMax_circNet`: Main lower bound theorem (`thm:lower`),
  proving `(2 : ℝ) ^ (N ^ 2 / 8) * ((1 / 2 : ℝ) ^ N / (2 * N)) - 1 ≤ PhiMax (circNet N)
  Finset.univ u (allOnes N)` for `N ≥ 8` with `3 ∤ N`.
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 1. Common-Stated-Unit Lower Bound on the Cyclic Substrate -/

/-- Specialization of the common-stated-unit lower bound (`lem:family`) to the window-$3$ cyclic
substrate `circNet N` on the full cycle `Finset.univ` in the all-ones state `allOnes N`. -/
theorem le_phiMax_circNet_of_statedUnit_family {N : ℕ} [NeZero N] (u : State N)
    (F : Finset (Finset (Finset.univ : Finset (ZMod N))))
    (p : InformationTheory.PurviewState (Finset.univ : Finset (ZMod N)))
    (c : ℝ) (hc : 0 < c)
    (hF_dist : ∀ M ∈ F, M ∈ InformationTheory.distinctionMechs
      ((circNet N).condSubstrate Finset.univ u)
      (fun j : (Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1))
    (hF_prop : ∀ M ∈ F, ∀ Zc zc Ze ze,
      InformationTheory.IsCongruentMaxPair
        ((circNet N).condSubstrate Finset.univ u)
        (fun j : (Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1) M Zc zc Ze ze →
        p ∈ InformationTheory.distinctionSupport Zc zc Ze ze ∧
        c ≤ InformationTheory.mechPhiD
            ((circNet N).condSubstrate Finset.univ u) M (fun i : M ↦ allOnes N i.1.1) /
          ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ)) :
    ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤
      InformationTheory.PhiMax (circNet N) Finset.univ u (allOnes N) :=
  InformationTheory.le_phiMax_of_statedUnit_family
    (circNet N) Finset.univ u (allOnes N) F p c hc hF_dist hF_prop

/-! ### 2. Lifted Family of Contiguous Arcs Containing `0` -/

/-- Lift a subset `M : Finset (ZMod N)` to the corresponding subset of
`(Finset.univ : Finset (ZMod N))`. -/
def liftUniv (N : ℕ) [NeZero N] (M : Finset (ZMod N)) :
    Finset (Finset.univ : Finset (ZMod N)) :=
  (Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ M

/-- Definitional unfolding of `liftUniv`. -/
theorem liftUniv_def (N : ℕ) [NeZero N] (M : Finset (ZMod N)) :
    liftUniv N M = (Finset.univ : Finset (ZMod N)).attach.filter fun i ↦ i.1 ∈ M := by
  unfold liftUniv; rfl

/-- Membership characterization for `liftUniv`. -/
@[simp, grind =]
theorem mem_liftUniv_iff (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    (i : (Finset.univ : Finset (ZMod N))) :
    i ∈ liftUniv N M ↔ i.1 ∈ M := by
  simp [liftUniv_def]

/-- `liftUniv N` is injective on `Finset (ZMod N)`. -/
theorem liftUniv_injective (N : ℕ) [NeZero N] : Function.Injective (liftUniv N) := by
  intro M₁ M₂ h
  ext z
  have hz : (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset (ZMod N))) ∈ liftUniv N M₁ ↔
      (⟨z, Finset.mem_univ z⟩ : (Finset.univ : Finset (ZMod N))) ∈ liftUniv N M₂ := by
    rw [h]
  simpa using hz

/-- The contiguous cyclic arc `arcAt N (-(s : ZMod N)) (s + e + 1)` running from `-s` through `0`
to `e`, lifted to `(Finset.univ : Finset (ZMod N))`. -/
def arcThroughZero (N : ℕ) [NeZero N] (p : ℕ × ℕ) :
    Finset (Finset.univ : Finset (ZMod N)) :=
  liftUniv N (arcAt N (-(p.1 : ZMod N)) (p.1 + p.2 + 1))

/-- Definitional unfolding of `arcThroughZero`. -/
theorem arcThroughZero_def (N : ℕ) [NeZero N] (p : ℕ × ℕ) :
    arcThroughZero N p = liftUniv N (arcAt N (-(p.1 : ZMod N)) (p.1 + p.2 + 1)) := by
  unfold arcThroughZero; rfl

/-- Membership characterization for `arcThroughZero`. -/
@[simp, grind =]
theorem mem_arcThroughZero_iff (N : ℕ) [NeZero N] (p : ℕ × ℕ)
    (i : (Finset.univ : Finset (ZMod N))) :
    i ∈ arcThroughZero N p ↔ i.1 ∈ arcAt N (-(p.1 : ZMod N)) (p.1 + p.2 + 1) := by
  simp [arcThroughZero_def]

/-- The family of lifted contiguous cyclic arcs through `0` indexed by pairs
`(s, e) ∈ Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2)`. -/
def arcFamilyThroughZero (N : ℕ) [NeZero N] :
    Finset (Finset (Finset.univ : Finset (ZMod N))) :=
  (Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2)).image (arcThroughZero N)

/-- Definitional unfolding of `arcFamilyThroughZero`. -/
theorem arcFamilyThroughZero_def (N : ℕ) [NeZero N] :
    arcFamilyThroughZero N =
      (Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2)).image (arcThroughZero N) := by
  unfold arcFamilyThroughZero; rfl

/-- For any `s, e : ℕ`, the residue `0 : ZMod N` belongs to `arcAt N (-(s : ZMod N)) (s + e + 1)`.
-/
theorem zero_mem_arcAt_neg_add (N s e : ℕ) :
    (0 : ZMod N) ∈ arcAt N (-(s : ZMod N)) (s + e + 1) := by
  rw [mem_arcAt_iff]
  exact ⟨s, by omega, neg_add_cancel (s : ZMod N)⟩

/-- Distinct index pairs `(s₁, e₁) ≠ (s₂, e₂)` in
`Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2)` yield distinct lifted arcs through `0`. -/
theorem arcThroughZero_injOn (N : ℕ) [NeZero N] :
    Set.InjOn (arcThroughZero N)
      ((Finset.Ico 1 (N / 2) ×ˢ Finset.Ico 1 (N - N / 2) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Ico, Set.mem_Ico] at hp₁ hp₂
  obtain ⟨⟨hs1_lo, hs1_hi⟩, ⟨he1_lo, he1_hi⟩⟩ := hp₁
  obtain ⟨⟨hs2_lo, hs2_hi⟩, ⟨he2_lo, he2_hi⟩⟩ := hp₂
  have harc_eq :
      arcAt N (-(p₁.1 : ZMod N)) (p₁.1 + p₁.2 + 1) =
        arcAt N (-(p₂.1 : ZMod N)) (p₂.1 + p₂.2 + 1) :=
    liftUniv_injective N heq
  obtain ⟨hstart, hlen⟩ :=
    arcAt_injOn (by omega : 1 ≤ p₁.1 + p₁.2 + 1) (by omega : p₁.1 + p₁.2 + 1 ≤ N - 1)
      (by omega : p₂.1 + p₂.2 + 1 ≤ N - 1) harc_eq
  have hcast : (p₁.1 : ZMod N) = (p₂.1 : ZMod N) := neg_inj.1 hstart
  rw [ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (by omega : p₁.1 < N), Nat.mod_eq_of_lt (by omega : p₂.1 < N)] at hcast
  exact Prod.ext hcast (by omega)

/-- Exact cardinality `(N / 2 - 1) * (N - N / 2 - 1)` of `arcFamilyThroughZero N`. -/
theorem card_arcFamilyThroughZero (N : ℕ) [NeZero N] :
    (arcFamilyThroughZero N).card = (N / 2 - 1) * (N - N / 2 - 1) := by
  rw [arcFamilyThroughZero_def, Finset.card_image_of_injOn (arcThroughZero_injOn N),
    Finset.card_product, Nat.card_Ico, Nat.card_Ico]

/-- For `8 ≤ N`, the arc family `arcFamilyThroughZero N` has at least `N ^ 2 / 8` members. -/
theorem eight_le_card_arcFamilyThroughZero (N : ℕ) [NeZero N] (hN : 8 ≤ N) :
    N ^ 2 / 8 ≤ (arcFamilyThroughZero N).card := by
  rw [card_arcFamilyThroughZero]
  set q := N / 2
  have hrem : N = 2 * q ∨ N = 2 * q + 1 := by omega
  rcases hrem with hN0 | hN1
  · have hq : 4 ≤ q := by omega
    have h1 : N / 2 - 1 = q - 1 := by omega
    have h2 : N - N / 2 - 1 = q - 1 := by omega
    rw [h1, h2]
    have hmul : N ^ 2 ≤ 8 * ((q - 1) * (q - 1)) := by
      rw [hN0]
      zify [show 1 ≤ q by omega]
      nlinarith
    exact Nat.div_le_of_le_mul hmul
  · have hq : 4 ≤ q := by omega
    have h1 : N / 2 - 1 = q - 1 := by omega
    have h2 : N - N / 2 - 1 = q := by omega
    rw [h1, h2]
    have hmul : N ^ 2 ≤ 8 * ((q - 1) * q) := by
      rw [hN1]
      zify [show 1 ≤ q by omega]
      nlinarith
    exact Nat.div_le_of_le_mul hmul

/-! ### 3. Support Size Bound and Main Lower Bound Theorem -/

/-- The distinction support of any congruent maximizing pair on `(Finset.univ : Finset (ZMod N))`
contains at most `2 * N` stated units. -/
theorem card_distinctionSupport_le_two_mul {N : ℕ} [NeZero N]
    (Zc : Finset (Finset.univ : Finset (ZMod N))) (zc : Zc → Bool)
    (Ze : Finset (Finset.univ : Finset (ZMod N))) (ze : Ze → Bool) :
    (InformationTheory.distinctionSupport Zc zc Ze ze).card ≤ 2 * N := by
  calc (InformationTheory.distinctionSupport Zc zc Ze ze).card
      ≤ Fintype.card (InformationTheory.PurviewState (Finset.univ : Finset (ZMod N))) :=
        Finset.card_le_univ _
    _ = 2 * N := by
        simp [Fintype.card_prod, Fintype.card_bool, ZMod.card, mul_comm]

private lemma card_arcFamilyThroughZero_add_one_le_sq (N : ℕ) [NeZero N] (hN : 8 ≤ N) :
    (arcFamilyThroughZero N).card + 1 ≤ N ^ 2 := by
  rw [card_arcFamilyThroughZero]
  have h2 : N - N / 2 - 1 ≤ N := by omega
  have hprod1 : (N / 2 - 1) * (N - N / 2 - 1) ≤ (N / 2 - 1) * N := Nat.mul_le_mul_left _ h2
  have hprod2 : (N / 2 - 1) * N ≤ (N - 1) * N := Nat.mul_le_mul_right _ (by omega)
  have hsq : (N - 1) * N + 1 ≤ N ^ 2 := by
    zify [show 1 ≤ N by omega]
    nlinarith
  omega

private lemma sq_le_two_pow_mul_two_mul : ∀ n : ℕ, 8 ≤ n → n ^ 2 ≤ 2 ^ n * (2 * n)
  | 0, h => by omega
  | n + 1, h => by
    by_cases hn8 : 8 ≤ n
    · have ih := sq_le_two_pow_mul_two_mul n hn8
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [hpow]
      nlinarith [Nat.one_le_two_pow (n := n)]
    · have hn : n = 7 := by omega
      subst hn
      norm_num

/-- Main Lower Bound Theorem (`thm:lower`): for every `N ≥ 8` not divisible by `3` and every
background state `u : State N`, the system integrated information `PhiMax` of `circNet N` on
`Finset.univ` in the all-ones state satisfies
`(2 : ℝ) ^ (N ^ 2 / 8) * ((1 / 2 : ℝ) ^ N / (2 * N)) - 1 ≤
  InformationTheory.PhiMax (circNet N) Finset.univ u (allOnes N)`. -/
theorem two_pow_sq_le_PhiMax_circNet {N : ℕ} [NeZero N]
    (h3 : ¬ (3 ∣ N)) (hN : 8 ≤ N) (u : State N) :
    (2 : ℝ) ^ (N ^ 2 / 8) * ((1 / 2 : ℝ) ^ N / (2 * N)) - 1 ≤
      InformationTheory.PhiMax (circNet N) Finset.univ u (allOnes N) := by
  let F := arcFamilyThroughZero N
  let p : InformationTheory.PurviewState (Finset.univ : Finset (ZMod N)) :=
    ⟨⟨0, Finset.mem_univ 0⟩, true⟩
  let c : ℝ := (1 / 2 : ℝ) ^ N / (2 * (N : ℝ))
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hF_dist : ∀ M ∈ F, M ∈ InformationTheory.distinctionMechs
      ((circNet N).condSubstrate Finset.univ u)
      (fun j : (Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1) := by
    intro M hM
    dsimp only [F] at hM
    rw [arcFamilyThroughZero_def, Finset.mem_image] at hM
    obtain ⟨q, hq, rfl⟩ := hM
    simp only [Finset.mem_product, Finset.mem_Ico] at hq
    have hdist := isDistinctionMech_arc (by omega : 3 ≤ N) h3 u (-(q.1 : ZMod N))
      (by omega : 3 ≤ q.1 + q.2 + 1)
    exact (InformationTheory.isDistinctionMech_iff_mem_distinctionMechs
      (circNet N) Finset.univ u (allOnes N) (Finset.subset_univ _)).1 hdist
  have hF_prop : ∀ M ∈ F, ∀ Zc zc Ze ze,
      InformationTheory.IsCongruentMaxPair
        ((circNet N).condSubstrate Finset.univ u)
        (fun j : (Finset.univ : Finset (ZMod N)) ↦ allOnes N j.1) M Zc zc Ze ze →
        p ∈ InformationTheory.distinctionSupport Zc zc Ze ze ∧
        c ≤ InformationTheory.mechPhiD
            ((circNet N).condSubstrate Finset.univ u) M (fun i : M ↦ allOnes N i.1.1) /
          ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ) := by
    intro M hM Zc zc Ze ze hpair
    dsimp only [F] at hM
    rw [arcFamilyThroughZero_def, Finset.mem_image] at hM
    obtain ⟨q, hq, rfl⟩ := hM
    simp only [Finset.mem_product, Finset.mem_Ico] at hq
    have hp_mem : p ∈ InformationTheory.distinctionSupport Zc zc Ze ze :=
      mem_support_of_isCongruentMaxPair_arc (by omega : 3 ≤ N) h3 u (-(q.1 : ZMod N))
        (by omega : 3 ≤ q.1 + q.2 + 1) hpair (zero_mem_arcAt_neg_add N q.1 q.2)
    have hphiD : (1 / 2 : ℝ) ^ N ≤ InformationTheory.mechPhiD
        ((circNet N).condSubstrate Finset.univ u) (arcThroughZero N q)
        (fun i : arcThroughZero N q ↦ allOnes N i.1.1) :=
      one_div_two_pow_le_mechPhiD_arc (by omega : 3 ≤ N) h3 u (-(q.1 : ZMod N))
        (by omega : 3 ≤ q.1 + q.2 + 1)
    have hsupp_pos : (0 : ℝ) < ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨p, hp_mem⟩
    have hsupp_le :
        ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast card_distinctionSupport_le_two_mul Zc zc Ze ze
    refine ⟨hp_mem, ?_⟩
    calc c = (1 / 2 : ℝ) ^ N / (2 * (N : ℝ)) := rfl
      _ ≤ (1 / 2 : ℝ) ^ N / ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (by norm_num) N) hsupp_pos hsupp_le
      _ ≤ InformationTheory.mechPhiD
            ((circNet N).condSubstrate Finset.univ u) (arcThroughZero N q)
            (fun i : arcThroughZero N q ↦ allOnes N i.1.1) /
          ((InformationTheory.distinctionSupport Zc zc Ze ze).card : ℝ) :=
          div_le_div_of_nonneg_right hphiD hsupp_pos.le
  have hfam := le_phiMax_circNet_of_statedUnit_family u F p c hc hF_dist hF_prop
  have hF_lt_pow : 1 + F.card ≤ 2 ^ F.card := by
    have hlt := Nat.lt_two_pow_self (n := F.card)
    omega
  have hcast_sub : ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) = (2 : ℝ) ^ F.card - 1 - (F.card : ℝ) := by
    have hsub1 : ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) =
        ((2 ^ F.card - 1 : ℕ) : ℝ) - (F.card : ℝ) :=
      Nat.cast_sub (by omega)
    have hsub0 : ((2 ^ F.card - 1 : ℕ) : ℝ) = ((2 ^ F.card : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ F.card), Nat.cast_one]
    rw [hsub1, hsub0, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_le : (2 : ℝ) ^ (N ^ 2 / 8) ≤ (2 : ℝ) ^ F.card :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (eight_le_card_arcFamilyThroughZero N hN)
  have hrem_le_one : ((F.card : ℝ) + 1) * c ≤ 1 := by
    have hnat : F.card + 1 ≤ 2 ^ N * (2 * N) :=
      (card_arcFamilyThroughZero_add_one_le_sq N hN).trans (sq_le_two_pow_mul_two_mul N hN)
    have hreal : (F.card : ℝ) + 1 ≤ (2 : ℝ) ^ N * (2 * (N : ℝ)) := by
      exact_mod_cast hnat
    have hprod_one : ((2 : ℝ) ^ N * (2 * (N : ℝ))) * c = 1 := by
      dsimp only [c]
      calc ((2 : ℝ) ^ N * (2 * (N : ℝ))) * ((1 / 2 : ℝ) ^ N / (2 * (N : ℝ)))
          = ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) * ((2 * (N : ℝ)) / (2 * (N : ℝ))) := by ring
        _ = ((2 * (1 / 2 : ℝ)) ^ N) * 1 := by rw [← mul_pow, div_self (by positivity)]
        _ = 1 := by norm_num
    calc ((F.card : ℝ) + 1) * c
        ≤ ((2 : ℝ) ^ N * (2 * (N : ℝ))) * c := mul_le_mul_of_nonneg_right hreal hc.le
      _ = 1 := hprod_one
  have hbound : (2 : ℝ) ^ (N ^ 2 / 8) * c - 1 ≤ ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c := by
    calc (2 : ℝ) ^ (N ^ 2 / 8) * c - 1
        ≤ (2 : ℝ) ^ F.card * c - ((F.card : ℝ) + 1) * c := by
          nlinarith [mul_le_mul_of_nonneg_right hpow_le hc.le, hrem_le_one]
      _ = ((2 : ℝ) ^ F.card - 1 - (F.card : ℝ)) * c := by ring
      _ = ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c := by rw [hcast_sub]
  exact hbound.trans hfam

end Papers.arxiv_2610_02219
