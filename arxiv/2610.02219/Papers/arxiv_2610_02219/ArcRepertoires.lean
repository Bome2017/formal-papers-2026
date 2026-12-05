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

/-!
# Arc Geometry and Effect Repertoires of the Window-3 Cycle

Formalization of the mechanism interior operator, contiguous cyclic arc geometry, and closed-form
effect repertoires and bipartition criteria for the window-$3$ cyclic substrate $\mathscr{A}_N$
from Section 6 (`prop:arcsare` and `prop:onlyarcs`) of A. Mayeux, *Existence of an infinite family
of substrates satisfying all the postulates of integrated information theory, exclusion included,
with arbitrarily large integrated information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.interiorUnits`: The mechanism interior operator $D(M)$ consisting of
  all units whose $3$-unit reading window lies inside $M$.
- `Papers.arxiv_2610_02219.interiorUnits_arcAt_of_lt`,
  `Papers.arxiv_2610_02219.interiorUnits_arcAt_of_ge`,
  `Papers.arxiv_2610_02219.biUnion_circWindow_interiorUnits_arcAt`: Exact interior and
  window-union identities for contiguous cyclic arcs.
- `Papers.arxiv_2610_02219.arcAt_injOn`,
  `Papers.arxiv_2610_02219.eq_univ_or_arcAt_of_interior_irreducible`: Uniqueness and
  irreducibility characterization of contiguous cyclic arcs.
- `Papers.arxiv_2610_02219.mechEffectRep_circNet_allOnes`,
  `Papers.arxiv_2610_02219.mechPartEffectRep_circNet_allOnes`,
  `Papers.arxiv_2610_02219.intrinsicDiff_mechEffectRep_circNet_allOnes`: Exact closed-form
  effect repertoires and intrinsic difference at the all-ones state.
- `Papers.arxiv_2610_02219.isMaxPurviewState_effect_allOnes`,
  `Papers.arxiv_2610_02219.one_le_mechPhiEffectPurview_arc`,
  `Papers.arxiv_2610_02219.one_le_mechPhiE_arc`,
  `Papers.arxiv_2610_02219.interior_irreducible_of_pos_mechPhiE`: Effect maximality, lower
  bounds on arcs, and necessity of interior irreducibility.
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 1. Interior Operator and Contiguous Arc Geometry -/

/-- The interior $D(M) = \{z \in \mathbb{Z}/N\mathbb{Z} \mid W_z \subseteq M\}$ of a subset
$M \subseteq \mathbb{Z}/N\mathbb{Z}$, consisting of all units whose $3$-unit reading window is
contained in $M$. -/
def interiorUnits (N : ℕ) [NeZero N] (M : Finset (ZMod N)) : Finset (ZMod N) :=
  Finset.univ.filter fun z : ZMod N ↦ circWindow N z ⊆ M

/-- Definitional unfolding of `interiorUnits`. -/
theorem interiorUnits_def (N : ℕ) [NeZero N] (M : Finset (ZMod N)) :
    interiorUnits N M = Finset.univ.filter fun z : ZMod N ↦ circWindow N z ⊆ M := by
  unfold interiorUnits; rfl

/-- Membership characterization for `interiorUnits`. -/
@[simp, grind =]
theorem mem_interiorUnits_iff (N : ℕ) [NeZero N] (M : Finset (ZMod N)) (z : ZMod N) :
    z ∈ interiorUnits N M ↔ circWindow N z ⊆ M := by simp [interiorUnits_def]

/-- Every element of `interiorUnits N M` belongs to `M`. -/
theorem interiorUnits_subset (N : ℕ) [NeZero N] (M : Finset (ZMod N)) :
    interiorUnits N M ⊆ M := fun z hz ↦ (mem_interiorUnits_iff N M z).1 hz (by simp)

/-- Monotonicity of `interiorUnits` with respect to subset inclusion. -/
theorem interiorUnits_mono (N : ℕ) [NeZero N] {M₁ M₂ : Finset (ZMod N)} (h : M₁ ⊆ M₂) :
    interiorUnits N M₁ ⊆ interiorUnits N M₂ := fun z hz ↦
  (mem_interiorUnits_iff N M₂ z).2 (((mem_interiorUnits_iff N M₁ z).1 hz).trans h)

/-- The interior of the full cycle is the full cycle. -/
@[simp, grind =]
theorem interiorUnits_univ (N : ℕ) [NeZero N] :
    interiorUnits N Finset.univ = Finset.univ := by ext z; simp

/-- Gap-$2$ closure of `interiorUnits N M`: if both `z` and `z + 2` lie in `interiorUnits N M`, then
so does `z + 1`. -/
theorem mem_interiorUnits_middle_of_endpoints (N : ℕ) [NeZero N] (M : Finset (ZMod N))
    {z : ZMod N} (hz0 : z ∈ interiorUnits N M) (hz2 : z + 2 ∈ interiorUnits N M) :
    z + 1 ∈ interiorUnits N M := by
  rw [mem_interiorUnits_iff] at hz0 hz2 ⊢
  intro w hw
  rcases (mem_circWindow_iff N (z + 1) w).1 hw with rfl | rfl | rfl
  · exact hz0 (by simp)
  · have h2 : z + 1 + 1 = z + 2 := by ring
    rw [h2]; exact hz0 (by simp)
  · have h3 : z + 1 + 2 = z + 2 + 1 := by ring
    rw [h3]; exact hz2 (by simp)

/-- For `L < N`, the interior of `arcAt N a L` is `arcAt N a (L - 2)`. -/
theorem interiorUnits_arcAt_of_lt {N : ℕ} [NeZero N] (a : ZMod N) {L : ℕ} (hL : L < N) :
    interiorUnits N (arcAt N a L) = arcAt N a (L - 2) := by
  ext z
  rw [mem_interiorUnits_iff, mem_arcAt_iff]
  constructor
  · intro hsub
    have hz0 : z ∈ arcAt N a L := hsub (by simp)
    rw [mem_arcAt_iff] at hz0
    obtain ⟨k₀, hk₀, rfl⟩ := hz0
    have hz1 : a + ↑k₀ + 1 ∈ arcAt N a L := hsub (by simp)
    have hz2 : a + ↑k₀ + 2 ∈ arcAt N a L := hsub (by simp)
    rw [mem_arcAt_iff] at hz1 hz2
    obtain ⟨k₁, hk₁, heq₁⟩ := hz1
    obtain ⟨k₂, hk₂, heq₂⟩ := hz2
    have hcast₁ : ((k₁ : ℕ) : ZMod N) = ((k₀ + 1 : ℕ) : ZMod N) := by
      push_cast; exact add_left_cancel (heq₁.trans (add_assoc a (k₀ : ZMod N) 1))
    have hcast₂ : ((k₂ : ℕ) : ZMod N) = ((k₀ + 2 : ℕ) : ZMod N) := by
      push_cast; exact add_left_cancel (heq₂.trans (add_assoc a (k₀ : ZMod N) 2))
    rw [ZMod.natCast_eq_natCast_iff'] at hcast₁ hcast₂
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast₁ hcast₂
    exact ⟨k₀, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩ w hw
    rw [mem_arcAt_iff]
    rcases (mem_circWindow_iff N (a + (k : ZMod N)) w).1 hw with h0 | h1 | h2
    · exact ⟨k, by omega, h0.symm⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [h1]; simp only [Nat.cast_add, Nat.cast_one]; ring
    · refine ⟨k + 2, by omega, ?_⟩
      rw [h2]; simp only [Nat.cast_add, Nat.cast_ofNat]; ring

/-- Once `N ≤ L`, the interior of `arcAt N a L` is `Finset.univ`. -/
theorem interiorUnits_arcAt_of_ge {N : ℕ} [NeZero N] (a : ZMod N) {L : ℕ} (hL : N ≤ L) :
    interiorUnits N (arcAt N a L) = Finset.univ := by
  rw [arcAt_eq_univ_of_ge a hL, interiorUnits_univ]

/-- The union of `3`-unit windows over a nonempty arc `arcAt N a L` (`1 ≤ L`) is
`arcAt N a (L + 2)`. -/
theorem biUnion_circWindow_arcAt (N : ℕ) (a : ZMod N) {L : ℕ} (hL : 1 ≤ L) :
    (arcAt N a L).biUnion (circWindow N) = arcAt N a (L + 2) := by
  ext w
  simp only [Finset.mem_biUnion, mem_arcAt_iff, mem_circWindow_iff]
  constructor
  · rintro ⟨z, ⟨k, hk, rfl⟩, rfl | rfl | rfl⟩
    · exact ⟨k, by omega, rfl⟩
    · refine ⟨k + 1, by omega, ?_⟩; push_cast; ring
    · refine ⟨k + 2, by omega, ?_⟩; push_cast; ring
  · rintro ⟨m, hm, rfl⟩
    by_cases hmL : m < L
    · exact ⟨a + (m : ZMod N), ⟨m, hmL, rfl⟩, Or.inl rfl⟩
    · rcases (by omega : m = L ∨ m = L + 1) with hm_eq | hm_eq
      · refine ⟨a + ((L - 1 : ℕ) : ZMod N), ⟨L - 1, by omega, rfl⟩, Or.inr (Or.inl ?_)⟩
        have hL1 : m = (L - 1) + 1 := by omega
        conv_lhs => rw [hL1]
        push_cast; ring
      · refine ⟨a + ((L - 1 : ℕ) : ZMod N), ⟨L - 1, by omega, rfl⟩, Or.inr (Or.inr ?_)⟩
        have hL2 : m = (L - 1) + 2 := by omega
        conv_lhs => rw [hL2]
        push_cast; ring

/-- For `3 ≤ L`, the union of windows over `interiorUnits N (arcAt N a L)` recovers
`arcAt N a L`. -/
theorem biUnion_circWindow_interiorUnits_arcAt {N : ℕ} [NeZero N] (a : ZMod N)
    {L : ℕ} (hL : 3 ≤ L) :
    (interiorUnits N (arcAt N a L)).biUnion (circWindow N) = arcAt N a L := by
  by_cases hLN : L < N
  · rw [interiorUnits_arcAt_of_lt a hLN, biUnion_circWindow_arcAt N a (by omega)]
    have hL2 : L - 2 + 2 = L := by omega
    rw [hL2]
  · have hge : N ≤ L := by omega
    rw [interiorUnits_arcAt_of_ge a hge, arcAt_eq_univ_of_ge a hge]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨w, by simp⟩

/-- Uniqueness of the starting endpoint of a proper nonempty arc `arcAt N a L`. -/
theorem start_unique_of_arcAt {N : ℕ} {a z : ZMod N} {L : ℕ}
    (hz : z ∈ arcAt N a L) (hz_prev : z - 1 ∉ arcAt N a L) : z = a := by
  obtain ⟨k, hk, rfl⟩ := (mem_arcAt_iff N a z L).1 hz
  by_cases hk0 : k = 0
  · subst hk0; simp
  · exfalso; apply hz_prev; rw [mem_arcAt_iff]
    refine ⟨k - 1, by omega, ?_⟩
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1]
    push_cast; ring

/-- Distinct pairs `(a, L)` with `1 ≤ L ≤ N - 1` define distinct contiguous arcs `arcAt N a L`. -/
theorem arcAt_injOn {N : ℕ} {a₁ a₂ : ZMod N} {L₁ L₂ : ℕ}
    (h1_lo : 1 ≤ L₁) (h1_hi : L₁ ≤ N - 1) (h2_hi : L₂ ≤ N - 1)
    (heq : arcAt N a₁ L₁ = arcAt N a₂ L₂) : a₁ = a₂ ∧ L₁ = L₂ := by
  have hL : L₁ = L₂ := by
    have hc1 := card_arcAt_of_le a₁ (by omega : L₁ ≤ N)
    have hc2 := card_arcAt_of_le a₂ (by omega : L₂ ≤ N)
    rw [heq] at hc1; omega
  subst hL
  have ha₁_mem : a₁ ∈ arcAt N a₂ L₁ := by rw [← heq, mem_arcAt_iff]; exact ⟨0, by omega, by simp⟩
  have ha₁_prev : a₁ - 1 ∉ arcAt N a₂ L₁ := by
    rw [← heq, mem_arcAt_iff]
    rintro ⟨k, hk, h⟩
    have h' : a₁ + ((k + 1 : ℕ) : ZMod N) = a₁ + 0 := by push_cast; rw [← add_assoc, h]; ring
    have hle := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff (k + 1) N).1 (add_left_cancel h'))
    omega
  exact ⟨start_unique_of_arcAt ha₁_mem ha₁_prev, rfl⟩

/-- If `D := interiorUnits N M` is nonempty, covers `M` via windows, and admits no nontrivial
partition `D = A ∪ B` with disjoint window unions, then either `M = Finset.univ` or
`M = arcAt N a L` for some `a : ZMod N` and `3 ≤ L ≤ N - 1`. -/
theorem eq_univ_or_arcAt_of_interior_irreducible {N : ℕ} [NeZero N]
    (M : Finset (ZMod N))
    (hD_ne : (interiorUnits N M).Nonempty)
    (hD_cover : (interiorUnits N M).biUnion (circWindow N) = M)
    (hD_irred : ∀ A B : Finset (ZMod N),
      Disjoint A B → A ∪ B = interiorUnits N M → A.Nonempty → B.Nonempty →
      ¬ Disjoint (A.biUnion (circWindow N)) (B.biUnion (circWindow N))) :
    M = Finset.univ ∨ ∃ (a : ZMod N) (L : ℕ), 3 ≤ L ∧ L ≤ N - 1 ∧ M = arcAt N a L := by
  let D := interiorUnits N M
  by_cases hD_univ : D = Finset.univ
  · left; rw [← hD_cover]
    change D.biUnion (circWindow N) = Finset.univ
    rw [hD_univ]; ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨w, by simp⟩
  · have hex_notMem : ∃ w₀ : ZMod N, w₀ ∉ D := by
      by_contra hall; push Not at hall; apply hD_univ; ext z; simp [hall z]
    obtain ⟨z₀, hz₀⟩ := hD_ne
    obtain ⟨w₀, hw₀⟩ := hex_notMem
    have hex_start : ∃ a ∈ D, a - 1 ∉ D := by
      have hpos : ∃ k : ℕ, 1 ≤ k ∧ w₀ + (k : ZMod N) ∈ D := by
        refine ⟨(z₀ - w₀).val, ?_, ?_⟩
        · by_contra h0
          have hz_eq : z₀ = w₀ := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega))
          exact hw₀ (hz_eq ▸ hz₀)
        · rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hz₀
      classical
      let k₀ := Nat.find hpos
      have hk₀ := Nat.find_spec hpos
      refine ⟨w₀ + (k₀ : ZMod N), hk₀.2, ?_⟩
      by_cases hk1 : k₀ = 1
      · rw [hk1]; simpa using hw₀
      · intro hprev
        apply Nat.find_min hpos (by omega : k₀ - 1 < k₀)
        refine ⟨by omega, ?_⟩
        have hcast : ((k₀ : ℕ) : ZMod N) = ((k₀ - 1 : ℕ) : ZMod N) + 1 := by
          have hk' : k₀ = (k₀ - 1) + 1 := by omega
          conv_lhs => rw [hk']
          push_cast; rfl
        have heq : w₀ + ((k₀ - 1 : ℕ) : ZMod N) = w₀ + (k₀ : ZMod N) - 1 := by rw [hcast]; ring
        rwa [heq]
    obtain ⟨a, haD, ha_prev⟩ := hex_start
    have hex_end : ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ a + (k : ZMod N) ∉ D := by
      refine ⟨(w₀ - a).val, ?_, ZMod.val_lt _, ?_⟩
      · by_contra h0
        have hw_eq : w₀ = a := sub_eq_zero.1 ((ZMod.val_eq_zero _).1 (by omega))
        exact hw₀ (hw_eq ▸ haD)
      · rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hw₀
    classical
    let K := Nat.find hex_end
    have hK_spec := Nat.find_spec hex_end
    have hK1 : 1 ≤ K := hK_spec.1
    have hKN : K < N := hK_spec.2.1
    have hK_out : a + (K : ZMod N) ∉ D := hK_spec.2.2
    have hA_sub : arcAt N a K ⊆ D := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := (mem_arcAt_iff N a z K).1 hz
      by_cases hm0 : m = 0
      · subst hm0; simpa using haD
      · by_contra hm_out; exact Nat.find_min hex_end hm ⟨by omega, by omega, hm_out⟩
    let A := arcAt N a K
    let B := D \ A
    have hB_empty : B = ∅ := by
      by_contra hB_ne
      have hA_ne : A.Nonempty := ⟨a, (mem_arcAt_iff N a a K).2 ⟨0, by omega, by simp⟩⟩
      apply hD_irred A B Finset.disjoint_sdiff (Finset.union_sdiff_of_subset hA_sub) hA_ne
        (Finset.nonempty_iff_ne_empty.2 hB_ne)
      rw [Finset.disjoint_left]
      intro w hwA hwB
      rw [biUnion_circWindow_arcAt N a hK1, mem_arcAt_iff] at hwA
      obtain ⟨r, hr, rfl⟩ := hwA
      obtain ⟨y, hyB, hwy⟩ := Finset.mem_biUnion.1 hwB
      obtain ⟨hyD, hyA⟩ := Finset.mem_sdiff.1 hyB
      have hy_diff :
          (∃ m < K, y = a + (m : ZMod N)) ∨
          y = a - 1 ∨ y = a - 2 ∨ y = a + (K : ZMod N) ∨ y = a + ((K + 1 : ℕ) : ZMod N) := by
        rcases (mem_circWindow_iff N y (a + ↑r)).1 hwy with h0 | h1 | h2
        · by_cases hrK : r < K
          · exact Or.inl ⟨r, hrK, h0.symm⟩
          · rcases (by omega : r = K ∨ r = K + 1) with hr_eq | hr_eq
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hr_eq ▸ h0.symm))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (hr_eq ▸ h0.symm))))
        · rcases (by omega : r = 0 ∨ (1 ≤ r ∧ r ≤ K) ∨ r = K + 1) with rfl | ⟨hr1, hrK⟩ | hr_eq
          · exact Or.inr (Or.inl (add_right_cancel (b := 1) (by rw [← h1]; simp)))
          · left; refine ⟨r - 1, by omega, add_right_cancel (b := 1) ?_⟩
            have hr' : r = (r - 1) + 1 := by omega
            calc y + 1 = a + (r : ZMod N) := h1.symm
              _ = a + ((r - 1 : ℕ) : ZMod N) + 1 := by
                conv_lhs => rw [hr']
                push_cast; ring
          · right; right; right; left
            have h1' : y + 1 = a + ((K + 1 : ℕ) : ZMod N) := hr_eq ▸ h1.symm
            exact add_right_cancel (b := 1) (h1'.trans (by push_cast; ring))
        · rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr2
          · exact Or.inr (Or.inr (Or.inl (add_right_cancel (b := 2) (by rw [← h2]; ring))))
          · exact Or.inr (Or.inl (add_right_cancel (b := 2) (by rw [← h2]; push_cast; ring)))
          · left; refine ⟨r - 2, by omega, add_right_cancel (b := 2) ?_⟩
            have hr' : r = (r - 2) + 2 := by omega
            calc y + 2 = a + (r : ZMod N) := h2.symm
              _ = a + ((r - 2 : ℕ) : ZMod N) + 2 := by
                conv_lhs => rw [hr']
                push_cast; ring
      rcases hy_diff with ⟨m, hm, rfl⟩ | rfl | rfl | rfl | rfl
      · exact hyA ((mem_arcAt_iff N a _ K).2 ⟨m, hm, rfl⟩)
      · exact ha_prev hyD
      · have h2 : a - 2 + 2 = a := by ring
        have hmid := mem_interiorUnits_middle_of_endpoints N M hyD (by rwa [h2])
        have hp : a - 2 + 1 = a - 1 := by ring
        exact ha_prev (hp ▸ hmid)
      · exact hK_out hyD
      · have hprev_mem : a + ((K - 1 : ℕ) : ZMod N) ∈ D :=
          hA_sub ((mem_arcAt_iff N a _ K).2 ⟨K - 1, by omega, rfl⟩)
        have hstep2 : a + ((K - 1 : ℕ) : ZMod N) + 2 = a + ((K + 1 : ℕ) : ZMod N) := by
          have hK2 : K + 1 = (K - 1) + 2 := by omega
          conv_rhs => rw [hK2]
          push_cast; ring
        have hmid := mem_interiorUnits_middle_of_endpoints N M hprev_mem (hstep2 ▸ hyD)
        have hstep1 : a + ((K - 1 : ℕ) : ZMod N) + 1 = a + (K : ZMod N) := by
          have hK1' : K = (K - 1) + 1 := by omega
          conv_rhs => rw [hK1']
          push_cast; ring
        rw [hstep1] at hmid; exact hK_out hmid
    have hD_eq : interiorUnits N M = A := by
      have hu := Finset.union_sdiff_of_subset hA_sub
      change A ∪ B = D at hu
      rw [hB_empty, Finset.union_empty] at hu
      exact hu.symm
    have hM_eq : M = arcAt N a (K + 2) := by
      rw [← hD_cover, hD_eq]; exact biUnion_circWindow_arcAt N a hK1
    by_cases hK_hi : K + 2 ≤ N - 1
    · exact Or.inr ⟨a, K + 2, by omega, hK_hi, hM_eq⟩
    · left; rw [hM_eq]; exact arcAt_eq_univ_of_ge a (by omega)

/-! ### 2. Effect Repertoire and Effect Bipartition Criterion -/

/-- Flip the Boolean state at a single unit `w₀ : ZMod N`. -/
def flipAt (N : ℕ) (w₀ : ZMod N) (x : State N) : State N :=
  fun w ↦ if w = w₀ then !x w₀ else x w

/-- Definitional unfolding of `flipAt`. -/
theorem flipAt_def (N : ℕ) (w₀ : ZMod N) (x : State N) :
    flipAt N w₀ x = fun w ↦ if w = w₀ then !x w₀ else x w := by unfold flipAt; rfl

/-- Evaluation of `flipAt` at the flipped unit `w₀`. -/
@[simp, grind =]
theorem flipAt_self (N : ℕ) (w₀ : ZMod N) (x : State N) :
    flipAt N w₀ x w₀ = !x w₀ := by simp [flipAt_def]

/-- Evaluation of `flipAt` away from `w₀`. -/
@[simp, grind =]
theorem flipAt_of_ne (N : ℕ) (w₀ : ZMod N) (x : State N) {w : ZMod N} (hw : w ≠ w₀) :
    flipAt N w₀ x w = x w := by simp [flipAt_def, hw]

/-- `flipAt N w₀` is an involution on `State N`. -/
@[simp, grind =]
theorem flipAt_involutive (N : ℕ) (w₀ : ZMod N) (x : State N) :
    flipAt N w₀ (flipAt N w₀ x) = x := by
  ext w; by_cases hw : w = w₀ <;> simp [hw]

/-- Flipping outside `S` preserves membership in `agreeSet S sS`. -/
theorem flipAt_mem_agreeSet_iff {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (sS : S → Bool)
    {w₀ : ZMod N} (hw₀ : w₀ ∉ S) (x : State N) :
    flipAt N w₀ x ∈ InformationTheory.agreeSet S sS ↔ x ∈ InformationTheory.agreeSet S sS := by
  simp only [InformationTheory.mem_agreeSet_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;>
    have hne : i.1 ≠ w₀ := fun heq ↦ hw₀ (heq ▸ i.2)
  · simpa [hne] using h i
  · simp [hne, h i]

private lemma window_pairwise_ne {N : ℕ} (hN : 3 ≤ N) (j : ZMod N) :
    j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by
  have h1 : (1 : ZMod N) ≠ 0 := fun h ↦ by
    have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 1 N).1 (by simpa using h))
    omega
  have h2 : (2 : ZMod N) ≠ 0 := fun h ↦ by
    have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 N).1 (by simpa using h))
    omega
  refine ⟨fun h ↦ h1 (add_left_cancel (h.trans (add_zero j).symm)),
    fun h ↦ h2 (add_left_cancel (h.trans (add_zero j).symm)),
    fun h ↦ h1 ?_⟩
  have h' : j + 1 + 1 = j + 1 + 0 := by
    calc j + 1 + 1 = j + 2 := by ring
      _ = j + 1 := h
      _ = j + 1 + 0 := by ring
  exact add_left_cancel h'

/-- For `3 ≤ N`, flipping any unit `w₀ ∈ circWindow N j` negates `circStep N x j`. -/
theorem circStep_flipAt {N : ℕ} (hN : 3 ≤ N) (x : State N) {j w₀ : ZMod N}
    (hw₀ : w₀ ∈ circWindow N j) :
    circStep N (flipAt N w₀ x) j = !(circStep N x j) := by
  obtain ⟨hne10, hne20, hne21⟩ := window_pairwise_ne hN j
  simp only [circStep_apply]
  rcases (mem_circWindow_iff N j w₀).1 hw₀ with rfl | rfl | rfl
  · rw [flipAt_self, flipAt_of_ne N w₀ x hne10, flipAt_of_ne N w₀ x hne20]
    cases x w₀ <;> cases x (w₀ + 1) <;> cases x (w₀ + 2) <;> rfl
  · rw [flipAt_of_ne N (j + 1) x hne10.symm, flipAt_self, flipAt_of_ne N (j + 1) x hne21]
    cases x j <;> cases x (j + 1) <;> cases x (j + 2) <;> rfl
  · rw [flipAt_of_ne N (j + 2) x hne20.symm, flipAt_of_ne N (j + 2) x hne21.symm, flipAt_self]
    cases x j <;> cases x (j + 1) <;> cases x (j + 2) <;> rfl

/-- Averaging the indicator of `P : State N → Bool` over `agreeSet S sS` yields `1 / 2` whenever
an involution `flipAt N w₀` (`w₀ ∉ S`) flips `P`. -/
theorem half_pow_mul_sum_agreeSet_eq_half {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (sS : S → Bool) {w₀ : ZMod N} (hw₀ : w₀ ∉ S) (P : State N → Bool)
    (hflip : ∀ x : State N, P (flipAt N w₀ x) = !(P x)) :
    ((1 / 2 : ℝ) ^ (Fintype.card (ZMod N) - S.card)) *
      (∑ x ∈ InformationTheory.agreeSet S sS, if P x then (1 : ℝ) else 0) = 1 / 2 := by
  let A := InformationTheory.agreeSet S sS
  have hsum_flip :
      ∑ x ∈ A, (if P (flipAt N w₀ x) then (1 : ℝ) else 0) =
        ∑ x ∈ A, (if P x then (1 : ℝ) else 0) := by
    refine Finset.sum_bij (fun x _ ↦ flipAt N w₀ x)
      (fun x hx ↦ (flipAt_mem_agreeSet_iff S sS hw₀ x).2 hx)
      (fun x₁ _ x₂ _ h ↦ by have h' := congrArg (flipAt N w₀) h; simpa using h')
      (fun x hx ↦ ⟨flipAt N w₀ x, (flipAt_mem_agreeSet_iff S sS hw₀ x).2 hx,
        flipAt_involutive N w₀ x⟩)
      (fun _ _ ↦ rfl)
  have hpair :
      (∑ x ∈ A, (if P x then (1 : ℝ) else 0)) +
        (∑ x ∈ A, (if P (flipAt N w₀ x) then (1 : ℝ) else 0)) = (A.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ A,
        (if P x then (1 : ℝ) else 0) + (if P (flipAt N w₀ x) then (1 : ℝ) else 0) = 1 := by
      intro x _; rw [hflip x]; cases P x <;> norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_flip, ← two_mul, InformationTheory.card_agreeSet] at hpair
  push_cast at hpair
  have hsum : ∑ x ∈ A, (if P x then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (Fintype.card (ZMod N) - S.card) := by linarith
  rw [hsum]
  calc ((1 / 2 : ℝ) ^ (Fintype.card (ZMod N) - S.card)) *
        ((1 / 2 : ℝ) * (2 : ℝ) ^ (Fintype.card (ZMod N) - S.card))
      = (1 / 2 : ℝ) *
          (((1 / 2 : ℝ) * 2) ^ (Fintype.card (ZMod N) - S.card)) := by
        rw [mul_pow]; ring
    _ = 1 / 2 := by norm_num

/-- If `3 ≤ N` and `j ∉ interiorUnits N M`, then `mechUnitEffectTpm (circNet N) M m j = 1 / 2`. -/
theorem mechUnitEffectTpm_circNet_of_notMem_interior {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (M : Finset (ZMod N)) (m : M → Bool) {j : ZMod N} (hj : j ∉ interiorUnits N M) :
    InformationTheory.mechUnitEffectTpm (circNet N) M m j = 1 / 2 := by
  obtain ⟨w₀, hw₀_win, hw₀_notM⟩ := Finset.not_subset.1 ((mem_interiorUnits_iff N M j).not.1 hj)
  rw [InformationTheory.mechUnitEffectTpm_def]
  simp only [tpm_circNet]
  exact half_pow_mul_sum_agreeSet_eq_half M m hw₀_notM (fun x ↦ circStep N x j)
    (fun x ↦ circStep_flipAt hN x hw₀_win)

/-- If `j ∈ interiorUnits N M`, then at the all-ones mechanism state `mechUnitEffectTpm` equals `1`.
-/
theorem mechUnitEffectTpm_circNet_allOnes_of_mem_interior {N : ℕ} [NeZero N] (M : Finset (ZMod N))
    {j : ZMod N} (hj : j ∈ interiorUnits N M) :
    InformationTheory.mechUnitEffectTpm (circNet N) M (fun _ ↦ true) j = 1 := by
  rw [mem_interiorUnits_iff] at hj
  rw [InformationTheory.mechUnitEffectTpm_def]
  have hsum : ∑ x ∈ InformationTheory.agreeSet M (fun _ ↦ true), (circNet N).tpm j x =
      (2 : ℝ) ^ (Fintype.card (ZMod N) - M.card) := by
    have h1 : ∀ x ∈ InformationTheory.agreeSet M (fun _ ↦ true), (circNet N).tpm j x = 1 := by
      intro x hx
      rw [InformationTheory.mem_agreeSet_iff] at hx
      have hcongr : circStep N x j = circStep N (allOnes N) j :=
        circStep_congr_window N fun w hw ↦ by rw [hx ⟨w, hj hw⟩, allOnes_apply]
      rw [tpm_circNet, hcongr, circStep_allOnes, allOnes_apply]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, InformationTheory.card_agreeSet, nsmul_eq_mul,
      mul_one]
    push_cast; rfl
  rw [hsum, ← mul_pow]; norm_num

/-- Closed-form evaluation of `mechEffectRep` for `circNet N` at the all-ones mechanism state. -/
theorem mechEffectRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) (M Z : Finset (ZMod N))
    (yZ : Z → Bool) :
    InformationTheory.mechEffectRep (circNet N) M (fun _ ↦ true) Z yZ =
      if ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true then
        (1 / 2 : ℝ) ^ (Z \ interiorUnits N M).card
      else 0 := by
  classical
  rw [InformationTheory.mechEffectRep_def]
  by_cases hall : ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
    have hprod :
        ∏ j : Z, InformationTheory.BinarySubstrate.probBit
          (InformationTheory.mechUnitEffectTpm (circNet N) M (fun _ ↦ true) j.1) (yZ j) =
        ∏ j : Z, (if j.1 ∈ interiorUnits N M then (1 : ℝ) else 1 / 2) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 ∈ interiorUnits N M
      · rw [mechUnitEffectTpm_circNet_allOnes_of_mem_interior M hj,
          hall j (Finset.mem_inter.2 ⟨j.2, hj⟩), InformationTheory.BinarySubstrate.probBit_true,
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
      · rw [mechUnitEffectTpm_circNet_of_notMem_interior hN M _ hj,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        cases yZ j <;> norm_num [InformationTheory.BinarySubstrate.probBit_def]
    rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    refine Finset.card_bij (fun (j : Z) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_sdiff.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Finset.mem_sdiff.1 hz).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hz).2⟩, rfl⟩)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    push Not at hall
    obtain ⟨j, hj_inter, hy_false⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [mechUnitEffectTpm_circNet_allOnes_of_mem_interior M (Finset.mem_inter.1 hj_inter).2,
      Bool.eq_false_iff.2 hy_false, InformationTheory.BinarySubstrate.probBit_false, sub_self]

/-- Deterministic purview subset induced on the effect side by a bipartition `π`. -/
def partEffectDetSet {N : ℕ} [NeZero N] {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) : Finset (ZMod N) :=
  (π.Z₁ ∩ interiorUnits N π.M₁) ∪ (π.Z₂ ∩ interiorUnits N π.M₂)

/-- Definitional unfolding of `partEffectDetSet`. -/
theorem partEffectDetSet_def {N : ℕ} [NeZero N] {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) :
    partEffectDetSet π = (π.Z₁ ∩ interiorUnits N π.M₁) ∪ (π.Z₂ ∩ interiorUnits N π.M₂) := by
  unfold partEffectDetSet; rfl

/-- Membership characterization for `partEffectDetSet`. -/
@[simp, grind =]
theorem mem_partEffectDetSet_iff {N : ℕ} [NeZero N] {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) (z : ZMod N) :
    z ∈ partEffectDetSet π ↔
      (z ∈ π.Z₁ ∧ z ∈ interiorUnits N π.M₁) ∨ (z ∈ π.Z₂ ∧ z ∈ interiorUnits N π.M₂) := by
  simp [partEffectDetSet_def]

/-- `partEffectDetSet π` is always a subset of `Z ∩ interiorUnits N M`. -/
theorem partEffectDetSet_subset {N : ℕ} [NeZero N] {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) :
    partEffectDetSet π ⊆ Z ∩ interiorUnits N M := by
  intro z hz
  rcases Finset.mem_union.1 hz with hz1 | hz2
  · obtain ⟨h1, hd1⟩ := Finset.mem_inter.1 hz1
    exact Finset.mem_inter.2 ⟨π.subset_Z_left h1, interiorUnits_mono N π.subset_M_left hd1⟩
  · obtain ⟨h2, hd2⟩ := Finset.mem_inter.1 hz2
    exact Finset.mem_inter.2 ⟨π.subset_Z_right h2, interiorUnits_mono N π.subset_M_right hd2⟩

/-- Closed-form evaluation of `mechPartEffectRep` for `circNet N` at the all-ones state. -/
theorem mechPartEffectRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N) {M Z : Finset (ZMod N)}
    (π : InformationTheory.MechBipartition M Z) (yZ : Z → Bool) :
    InformationTheory.mechPartEffectRep (circNet N) M (fun _ ↦ true) Z π yZ =
      if ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true then
        (1 / 2 : ℝ) ^ (Z \ partEffectDetSet π).card
      else 0 := by
  rw [InformationTheory.mechPartEffectRep_def]
  have hr1 : InformationTheory.restrictSub π.subset_M_left (fun _ : M ↦ true) = fun _ ↦ true := rfl
  have hr2 : InformationTheory.restrictSub π.subset_M_right (fun _ : M ↦ true) = fun _ ↦ true := rfl
  rw [hr1, hr2, mechEffectRep_circNet_allOnes hN, mechEffectRep_circNet_allOnes hN]
  have hcond :
      ((∀ j : π.Z₁, j.1 ∈ π.Z₁ ∩ interiorUnits N π.M₁ →
          InformationTheory.restrictSub π.subset_Z_left yZ j = true) ∧
       (∀ j : π.Z₂, j.1 ∈ π.Z₂ ∩ interiorUnits N π.M₂ →
          InformationTheory.restrictSub π.subset_Z_right yZ j = true)) ↔
      (∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true) := by
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun hall ↦
      ⟨fun j hj ↦ hall ⟨j.1, π.subset_Z_left j.2⟩ (Finset.mem_union_left _ hj),
       fun j hj ↦ hall ⟨j.1, π.subset_Z_right j.2⟩ (Finset.mem_union_right _ hj)⟩⟩
    rcases Finset.mem_union.1 hj with hj1 | hj2
    · exact h1 ⟨j.1, (Finset.mem_inter.1 hj1).1⟩ hj1
    · exact h2 ⟨j.1, (Finset.mem_inter.1 hj2).1⟩ hj2
  by_cases hall : ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true
  · obtain ⟨h1, h2⟩ := hcond.2 hall
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ← pow_add]
    congr 1
    rw [← Finset.card_union_of_disjoint
      (π.disjoint_Z.mono Finset.sdiff_subset Finset.sdiff_subset)]
    congr 1; ext z
    simp only [partEffectDetSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · rintro (⟨hz1, hd1⟩ | ⟨hz2, hd2⟩)
      · exact ⟨π.subset_Z_left hz1, fun h ↦ h.elim (fun h' ↦ hd1 h'.2)
          (fun h' ↦ Finset.disjoint_left.1 π.disjoint_Z hz1 h'.1)⟩
      · exact ⟨π.subset_Z_right hz2, fun h ↦ h.elim
          (fun h' ↦ Finset.disjoint_left.1 π.disjoint_Z h'.1 hz2) (fun h' ↦ hd2 h'.2)⟩
    · rintro ⟨hzZ, hnot⟩
      have hzU : z ∈ π.Z₁ ∪ π.Z₂ := by rw [π.union_Z]; exact hzZ
      rcases Finset.mem_union.1 hzU with hz1 | hz2
      · exact Or.inl ⟨hz1, fun hd1 ↦ hnot (Or.inl ⟨hz1, hd1⟩)⟩
      · exact Or.inr ⟨hz2, fun hd2 ↦ hnot (Or.inr ⟨hz2, hd2⟩)⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall)]
    have hnot_and : ¬ ((∀ j : π.Z₁, j.1 ∈ π.Z₁ ∩ interiorUnits N π.M₁ →
          InformationTheory.restrictSub π.subset_Z_left yZ j = true) ∧
        (∀ j : π.Z₂, j.1 ∈ π.Z₂ ∩ interiorUnits N π.M₂ →
          InformationTheory.restrictSub π.subset_Z_right yZ j = true)) :=
      fun h ↦ hall (hcond.1 h)
    by_cases h1 : ∀ j : π.Z₁, j.1 ∈ π.Z₁ ∩ interiorUnits N π.M₁ →
        InformationTheory.restrictSub π.subset_Z_left yZ j = true
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h2 ↦ hnot_and ⟨h1, h2⟩)), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private lemma card_filter_true_on_subset {N : ℕ} {Z : Finset (ZMod N)}
    (E : Finset (ZMod N)) (hE : E ⊆ Z) :
    (Finset.univ.filter fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ E → yZ j = true).card =
      2 ^ (Z.card - E.card) := by
  classical
  let comp : Finset Z := Finset.univ.filter fun j : Z ↦ j.1 ∉ E
  have hbij :
      (Finset.univ.filter fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ E → yZ j = true).card =
        (Finset.univ : Finset (comp → Bool)).card := by
    refine Finset.card_bij (fun (yZ : Z → Bool) _ (j : comp) ↦ yZ j.1)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ h; funext j
      by_cases hj : j.1 ∈ E
      · exact ((Finset.mem_filter.1 hy₁).2 j hj).trans ((Finset.mem_filter.1 hy₂).2 j hj).symm
      · exact congrFun h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    · intro w _
      let yZ : Z → Bool := fun j ↦
        if hj : j.1 ∈ E then true else w ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      refine ⟨yZ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj ↦ by simp [yZ, hj]⟩, ?_⟩
      funext j; simp [yZ, (Finset.mem_filter.1 j.2).2]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  congr 1
  have hcard_in : (Finset.univ.filter fun j : Z ↦ j.1 ∈ E).card = E.card :=
    Finset.card_bij (fun (j : Z) _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, hE hz⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Z))
    (p := fun j : Z ↦ j.1 ∈ E)
  dsimp only [comp]
  rw [hcard_in, Finset.card_univ, Fintype.card_coe] at hsum; omega

/-- Shared helper: whenever `rep` is uniform on a power-of-two set `A` containing `fun _ ↦ true`
and each `partRep π` is uniform on a superset `B π ⊇ A` of cardinality `2 ^ b π`, the all-`true`
state `fun _ ↦ true` attains `IsMaxPurviewState`. -/
theorem isMaxPurviewState_uniform_two_pow {S : Type*} [Fintype S] [DecidableEq S]
    (M Z : Finset S) (hne : Nonempty (InformationTheory.MechBipartition M Z))
    (rep : (Z → Bool) → ℝ)
    (partRep : InformationTheory.MechBipartition M Z → (Z → Bool) → ℝ)
    (phiZ : ℝ)
    (hphiZ : phiZ = Finset.univ.inf' (Finset.univ_nonempty_iff.2 hne) fun π ↦
      InformationTheory.intrinsicDiff rep (partRep π))
    (A : Finset (Z → Bool)) (a : ℕ) (h1A : (fun _ : Z ↦ true) ∈ A) (hA_card : A.card = 2 ^ a)
    (hrep : rep = fun w ↦ if w ∈ A then (1 / 2 : ℝ) ^ a else 0)
    (B : InformationTheory.MechBipartition M Z → Finset (Z → Bool))
    (b : InformationTheory.MechBipartition M Z → ℕ)
    (hAB : ∀ π, A ⊆ B π) (hB_card : ∀ π, (B π).card = 2 ^ (b π))
    (hpart : ∀ π, partRep π = fun w ↦ if w ∈ B π then (1 / 2 : ℝ) ^ (b π) else 0) :
    InformationTheory.IsMaxPurviewState M Z (fun _ ↦ true) rep partRep phiZ := by
  rw [InformationTheory.isMaxPurviewState_def, hphiZ]
  obtain ⟨π₀, _, hπ₀⟩ := Finset.exists_min_image Finset.univ
    (fun π ↦ InformationTheory.intrinsicDiff rep (partRep π)) (Finset.univ_nonempty_iff.2 hne)
  refine ⟨π₀, le_antisymm (Finset.le_inf' _ _ fun π _ ↦ hπ₀ π (Finset.mem_univ π))
    (Finset.inf'_le _ (Finset.mem_univ π₀)), ?_⟩
  have hab : a ≤ b π₀ := by
    have hle := Finset.card_le_card (hAB π₀)
    rw [hA_card, hB_card π₀] at hle
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hle
  rw [InformationTheory.intrinsicDiff_uniform_two_pow (hAB π₀) ⟨fun _ ↦ true, h1A⟩
    hA_card (hB_card π₀) hrep (hpart π₀)]
  have hp1 : rep (fun _ ↦ true) = (1 / 2 : ℝ) ^ a := by simp [hrep, h1A]
  have hq1 : partRep π₀ (fun _ ↦ true) = (1 / 2 : ℝ) ^ (b π₀) := by simp [hpart π₀, hAB π₀ h1A]
  have hp_ne : rep (fun _ ↦ true) ≠ 0 := by rw [hp1]; exact pow_ne_zero _ (by norm_num)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), hp1, hq1]
  have hinv2 : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hpow : (1 / 2 : ℝ) ^ a / (1 / 2 : ℝ) ^ (b π₀) = (2 : ℝ) ^ (b π₀ - a) := by
    have heq : b π₀ = a + (b π₀ - a) := by omega
    conv_lhs => rw [heq, pow_add, ← div_div, div_self (pow_ne_zero _ (by norm_num)),
      ← one_div_pow, one_div, hinv2]
  rw [hpow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_sub hab]

private lemma mechEffectRep_circNet_allOnes_eq_ite {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (M Z : Finset (ZMod N)) :
    InformationTheory.mechEffectRep (circNet N) M (fun _ ↦ true) Z =
      fun yZ ↦ if yZ ∈ Finset.univ.filter
          (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true) then
        (1 / 2 : ℝ) ^ (Z.card - (Z ∩ interiorUnits N M).card)
      else 0 := by
  funext yZ
  have hsdiffE : (Z \ interiorUnits N M).card = Z.card - (Z ∩ interiorUnits N M).card := by
    have hset : Z \ interiorUnits N M = Z \ (Z ∩ interiorUnits N M) := by ext z; simp
    rw [hset, Finset.card_sdiff_of_subset Finset.inter_subset_left]
  rw [mechEffectRep_circNet_allOnes hN, hsdiffE]
  by_cases h : ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true
  · have hyA : yZ ∈ Finset.univ.filter
        (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd hyA hn)]
  · have hyA : yZ ∉ Finset.univ.filter
        (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ Z ∩ interiorUnits N M → yZ j = true) :=
      fun hy ↦ h (Finset.mem_filter.1 hy).2
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp hyA)]

private lemma mechPartEffectRep_circNet_allOnes_eq_ite {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {M Z : Finset (ZMod N)} (π : InformationTheory.MechBipartition M Z) :
    InformationTheory.mechPartEffectRep (circNet N) M (fun _ ↦ true) Z π =
      fun yZ ↦ if yZ ∈ Finset.univ.filter
          (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true) then
        (1 / 2 : ℝ) ^ (Z.card - (partEffectDetSet π).card)
      else 0 := by
  funext yZ
  rw [mechPartEffectRep_circNet_allOnes hN,
    Finset.card_sdiff_of_subset ((partEffectDetSet_subset π).trans Finset.inter_subset_left)]
  by_cases h : ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true
  · have hyB : yZ ∈ Finset.univ.filter
        (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd hyB hn)]
  · have hyB : yZ ∉ Finset.univ.filter
        (fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true) :=
      fun hy ↦ h (Finset.mem_filter.1 hy).2
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp hyB)]

/-- Exact closed form for `intrinsicDiff` between `mechEffectRep` and `mechPartEffectRep` on
`circNet N` at the all-ones state. -/
theorem intrinsicDiff_mechEffectRep_circNet_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (M Z : Finset (ZMod N)) (π : InformationTheory.MechBipartition M Z) :
    InformationTheory.intrinsicDiff
        (InformationTheory.mechEffectRep (circNet N) M (fun _ ↦ true) Z)
        (InformationTheory.mechPartEffectRep (circNet N) M (fun _ ↦ true) Z π) =
      (1 / 2 : ℝ) ^ (Z \ interiorUnits N M).card *
        (((Z ∩ interiorUnits N M) \ partEffectDetSet π).card : ℝ) := by
  classical
  let E := Z ∩ interiorUnits N M
  let Eπ := partEffectDetSet π
  have hE_sub : E ⊆ Z := Finset.inter_subset_left
  have hEπ_sub_E : Eπ ⊆ E := partEffectDetSet_subset π
  have hEπ_sub : Eπ ⊆ Z := hEπ_sub_E.trans hE_sub
  let A := Finset.univ.filter fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ E → yZ j = true
  let B := Finset.univ.filter fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ Eπ → yZ j = true
  have hAB : A ⊆ B := fun yZ hyZ ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ _, fun j hj ↦ (Finset.mem_filter.1 hyZ).2 j (hEπ_sub_E hj)⟩
  have hcard1 : E.card ≤ Z.card := Finset.card_le_card hE_sub
  have hcard2 : Eπ.card ≤ E.card := Finset.card_le_card hEπ_sub_E
  have hsdiffE : (Z \ interiorUnits N M).card = Z.card - E.card := by
    have hset : Z \ interiorUnits N M = Z \ E := by ext z; simp [E]
    rw [hset, Finset.card_sdiff_of_subset hE_sub]
  have hcast : ((Z.card - Eπ.card : ℕ) : ℝ) - ((Z.card - E.card : ℕ) : ℝ) =
      ((E.card - Eπ.card : ℕ) : ℝ) := by
    have hnat : (Z.card - Eπ.card) - (Z.card - E.card) = E.card - Eπ.card := by omega
    conv_rhs => rw [← hnat]
    exact (Nat.cast_sub (by omega)).symm
  rw [InformationTheory.intrinsicDiff_uniform_two_pow hAB
    ⟨fun _ ↦ true, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩⟩
    (card_filter_true_on_subset E hE_sub) (card_filter_true_on_subset Eπ hEπ_sub)
    (mechEffectRep_circNet_allOnes_eq_ite hN M Z)
    (mechPartEffectRep_circNet_allOnes_eq_ite hN π),
    hcast, ← hsdiffE, ← Finset.card_sdiff_of_subset hEπ_sub_E]

/-- The all-`true` purview state attains the effect intrinsic difference on `circNet N` whenever
`MechBipartition M Z` is nonempty. -/
theorem isMaxPurviewState_effect_allOnes {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (M Z : Finset (ZMod N)) (hne : Nonempty (InformationTheory.MechBipartition M Z)) :
    InformationTheory.IsMaxPurviewState M Z (fun _ ↦ true)
      (InformationTheory.mechEffectRep (circNet N) M (fun _ ↦ true) Z)
      (InformationTheory.mechPartEffectRep (circNet N) M (fun _ ↦ true) Z)
      (InformationTheory.mechPhiEffectPurview (circNet N) M (fun _ ↦ true) Z) := by
  classical
  let E := Z ∩ interiorUnits N M
  have hE_sub : E ⊆ Z := Finset.inter_subset_left
  exact isMaxPurviewState_uniform_two_pow M Z hne _ _ _
    (by rw [InformationTheory.mechPhiEffectPurview_def, dite_eq_left hne])
    (Finset.univ.filter fun yZ : Z → Bool ↦ ∀ j : Z, j.1 ∈ E → yZ j = true)
    (Z.card - E.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩)
    (card_filter_true_on_subset E hE_sub) (mechEffectRep_circNet_allOnes_eq_ite hN M Z)
    (fun π ↦ Finset.univ.filter fun yZ : Z → Bool ↦
      ∀ j : Z, j.1 ∈ partEffectDetSet π → yZ j = true)
    (fun π ↦ Z.card - (partEffectDetSet π).card)
    (fun π yZ hyZ ↦ Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun j hj ↦ (Finset.mem_filter.1 hyZ).2 j (partEffectDetSet_subset π hj)⟩)
    (fun π ↦ card_filter_true_on_subset (partEffectDetSet π)
      ((partEffectDetSet_subset π).trans hE_sub))
    (fun π ↦ mechPartEffectRep_circNet_allOnes_eq_ite hN π)

/-- Positive `mechPhiEffectPurview` implies `Nonempty (MechBipartition M Z)`. -/
theorem nonempty_mechBipartition_of_pos_mechPhiEffectPurview {S : Type*} [Fintype S] [DecidableEq S]
    (subS : InformationTheory.BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (hpos : 0 < InformationTheory.mechPhiEffectPurview subS M m Z) :
    Nonempty (InformationTheory.MechBipartition M Z) := by
  by_contra h
  rw [InformationTheory.mechPhiEffectPurview_def, dite_eq_right h] at hpos
  exact lt_irrefl 0 hpos

/-- Positive `mechPhiCausePurview` implies `Nonempty (MechBipartition M Z)`. -/
theorem nonempty_mechBipartition_of_pos_mechPhiCausePurview {S : Type*} [Fintype S] [DecidableEq S]
    (subS : InformationTheory.BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (hpos : 0 < InformationTheory.mechPhiCausePurview subS M m Z) :
    Nonempty (InformationTheory.MechBipartition M Z) := by
  by_contra h
  rw [InformationTheory.mechPhiCausePurview_def, dite_eq_right h] at hpos
  exact lt_irrefl 0 hpos

/-- Any subset `M` of cardinality at least `2` admits a `MechBipartition M Z`. -/
theorem nonempty_mechBipartition_of_two_le_card {S : Type*} [DecidableEq S]
    {M : Finset S} (hM : 2 ≤ M.card) (Z : Finset S) :
    Nonempty (InformationTheory.MechBipartition M Z) := by
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.1 (by omega : 0 < M.card)
  have hM_rest_ne : (M \ {m₀}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hm₀),
      Finset.card_singleton]; omega
  let π : InformationTheory.MechBipartition M Z :=
    { M₁ := {m₀}, M₂ := M \ {m₀}, Z₁ := ∅, Z₂ := Z,
      disjoint_M := Finset.disjoint_left.2 fun x hx1 hx2 ↦ (Finset.mem_sdiff.1 hx2).2 hx1,
      union_M := Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.2 hm₀),
      disjoint_Z := Finset.disjoint_empty_left Z,
      union_Z := Finset.empty_union Z,
      nonempty_left := Or.inl (Finset.singleton_nonempty m₀),
      nonempty_right := Or.inl hM_rest_ne }
  exact ⟨π⟩

/-- Any subset `P ⊆ ZMod N` closed under `+ 1` within `arcAt N a K` that contains `a` must
contain the entire arc `arcAt N a K`. -/
theorem arcAt_subset_of_step {N : ℕ} (a : ZMod N) {K : ℕ} {P : Finset (ZMod N)}
    (ha : a ∈ P) (hstep : ∀ k : ℕ, k + 1 < K → a + (k : ZMod N) ∈ P →
      a + ((k + 1 : ℕ) : ZMod N) ∈ P) :
    arcAt N a K ⊆ P := by
  have hwalk : ∀ k : ℕ, k < K → a + (k : ZMod N) ∈ P := by
    intro k; induction k with
    | zero => intro _; simpa using ha
    | succ k ih => intro hk; exact hstep k hk (ih (by omega))
  intro z hz
  obtain ⟨k, hk, rfl⟩ := (mem_arcAt_iff N a z K).1 hz
  exact hwalk k hk

/-- If `arcAt N a K = P₁ ∪ P₂` and stepping `+ 1` inside `arcAt N a K` preserves membership in
`P₁` and `P₂`, then the entire arc lies in `P₁` or in `P₂`. -/
theorem arcAt_subset_left_or_right {N : ℕ} (a : ZMod N) {K : ℕ} (hK : 1 ≤ K)
    {P₁ P₂ : Finset (ZMod N)} (hU : P₁ ∪ P₂ = arcAt N a K)
    (hstep : ∀ z : ZMod N, z ∈ arcAt N a K → z + 1 ∈ arcAt N a K →
      ((z ∈ P₁ → z + 1 ∈ P₁) ∧ (z ∈ P₂ → z + 1 ∈ P₂))) :
    arcAt N a K ⊆ P₁ ∨ arcAt N a K ⊆ P₂ := by
  have ha : a ∈ P₁ ∪ P₂ := by rw [hU, mem_arcAt_iff]; exact ⟨0, by omega, by simp⟩
  rcases Finset.mem_union.1 ha with ha1 | ha2
  · left
    refine arcAt_subset_of_step a ha1 fun k hk hzk ↦ ?_
    have hstep_eq : a + (k : ZMod N) + 1 = a + ((k + 1 : ℕ) : ZMod N) := by push_cast; ring
    have hs := (hstep (a + (k : ZMod N))
      ((mem_arcAt_iff N a _ K).2 ⟨k, by omega, rfl⟩)
      (by rw [hstep_eq]; exact (mem_arcAt_iff N a _ K).2 ⟨k + 1, hk, rfl⟩)).1 hzk
    rwa [hstep_eq] at hs
  · right
    refine arcAt_subset_of_step a ha2 fun k hk hzk ↦ ?_
    have hstep_eq : a + (k : ZMod N) + 1 = a + ((k + 1 : ℕ) : ZMod N) := by push_cast; ring
    have hs := (hstep (a + (k : ZMod N))
      ((mem_arcAt_iff N a _ K).2 ⟨k, by omega, rfl⟩)
      (by rw [hstep_eq]; exact (mem_arcAt_iff N a _ K).2 ⟨k + 1, hk, rfl⟩)).2 hzk
    rwa [hstep_eq] at hs

/-- For an arc `M = arcAt N a L` with `3 ≤ N` and `3 ≤ L`, taking `Z = interiorUnits N M` yields
`1 ≤ mechPhiEffectPurview` at the all-ones state. -/
theorem one_le_mechPhiEffectPurview_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : ZMod N) {L : ℕ}
    (hL : 3 ≤ L) :
    (1 : ℝ) ≤ InformationTheory.mechPhiEffectPurview (circNet N) (arcAt N a L) (fun _ ↦ true)
      (interiorUnits N (arcAt N a L)) := by
  let M := arcAt N a L
  let D := interiorUnits N M
  have hD_cover : D.biUnion (circWindow N) = M := biUnion_circWindow_interiorUnits_arcAt a hL
  have hM_card : 3 ≤ M.card := by
    dsimp only [M]
    by_cases hLN : L ≤ N
    · rw [card_arcAt_of_le a hLN]; exact hL
    · rw [arcAt_eq_univ_of_ge a (by omega : N ≤ L), Finset.card_univ, ZMod.card]; exact hN
  have hne : Nonempty (InformationTheory.MechBipartition M D) :=
    nonempty_mechBipartition_of_two_le_card (by omega) D
  rw [InformationTheory.mechPhiEffectPurview_def, dite_eq_left hne]
  refine Finset.le_inf' _ _ fun π _ ↦ ?_
  rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN]
  have hsdiff_D : D \ interiorUnits N M = ∅ := by
    dsimp only [D]; exact Finset.sdiff_self (s₁ := interiorUnits N M)
  rw [hsdiff_D, Finset.card_empty, pow_zero, one_mul, Finset.inter_self]
  have hcard_pos : 1 ≤ (D \ partEffectDetSet π).card := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero]
    intro hemp
    have hD_sub : D ⊆ partEffectDetSet π := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have hZ_step : ∀ z ∈ D,
        (z ∈ π.Z₁ → circWindow N z ⊆ π.M₁) ∧ (z ∈ π.Z₂ → circWindow N z ⊆ π.M₂) := by
      intro z hz
      have hz' := hD_sub hz
      rw [partEffectDetSet, Finset.mem_union, Finset.mem_inter, Finset.mem_inter,
        mem_interiorUnits_iff, mem_interiorUnits_iff] at hz'
      refine ⟨fun hz1 ↦ ?_, fun hz2 ↦ ?_⟩
      · rcases hz' with ⟨_, h1⟩ | ⟨hz2, _⟩
        · exact h1
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_Z hz1 hz2)
      · rcases hz' with ⟨hz1, _⟩ | ⟨_, h2⟩
        · exact False.elim (Finset.disjoint_left.1 π.disjoint_Z hz1 hz2)
        · exact h2
    have hD_arc : ∃ (a' : ZMod N) (K' : ℕ), 1 ≤ K' ∧ D = arcAt N a' K' := by
      by_cases hLN : L < N
      · exact ⟨a, L - 2, by omega, interiorUnits_arcAt_of_lt a hLN⟩
      · exact ⟨a, N, by omega, (interiorUnits_arcAt_of_ge a (by omega)).trans
          (arcAt_eq_univ_of_ge a (le_refl N)).symm⟩
    obtain ⟨a', K', hK', hD_eq⟩ := hD_arc
    have hD_side : D ⊆ π.Z₁ ∨ D ⊆ π.Z₂ := by
      rw [hD_eq]
      refine arcAt_subset_left_or_right a' hK' (hD_eq ▸ π.union_Z) fun z hz hz1 ↦ ?_
      rw [← hD_eq] at hz hz1
      have hz1_U : z + 1 ∈ π.Z₁ ∪ π.Z₂ := by rw [π.union_Z]; exact hz1
      refine ⟨fun hz_in1 ↦ ?_, fun hz_in2 ↦ ?_⟩
      · have hw1 : z + 1 ∈ π.M₁ := (hZ_step z hz).1 hz_in1 (by simp)
        rcases Finset.mem_union.1 hz1_U with h1 | h2
        · exact h1
        · exact False.elim ((Finset.disjoint_left (α := ZMod N)).1 π.disjoint_M hw1
            ((hZ_step (z + 1) hz1).2 h2 (by simp)))
      · have hw2 : z + 1 ∈ π.M₂ := (hZ_step z hz).2 hz_in2 (by simp)
        rcases Finset.mem_union.1 hz1_U with h1 | h2
        · exact False.elim ((Finset.disjoint_left (α := ZMod N)).1 π.disjoint_M
            ((hZ_step (z + 1) hz1).1 h1 (by simp)) hw2)
        · exact h2
    rcases hD_side with hD1 | hD2
    · have hM_sub1 : M ⊆ π.M₁ := fun w hw ↦ by
        obtain ⟨z, hzD, hwz⟩ := Finset.mem_biUnion.1 (hD_cover.symm ▸ hw)
        exact (hZ_step z hzD).1 (hD1 hzD) hwz
      rcases π.nonempty_right with ⟨w, hw⟩ | ⟨z, hz⟩
      · exact Finset.disjoint_left.1 π.disjoint_M (hM_sub1 (π.subset_M_right hw)) hw
      · exact Finset.disjoint_left.1 π.disjoint_Z (hD1 (π.subset_Z_right hz)) hz
    · have hM_sub2 : M ⊆ π.M₂ := fun w hw ↦ by
        obtain ⟨z, hzD, hwz⟩ := Finset.mem_biUnion.1 (hD_cover.symm ▸ hw)
        exact (hZ_step z hzD).2 (hD2 hzD) hwz
      rcases π.nonempty_left with ⟨w, hw⟩ | ⟨z, hz⟩
      · exact Finset.disjoint_left.1 π.disjoint_M hw (hM_sub2 (π.subset_M_left hw))
      · exact Finset.disjoint_left.1 π.disjoint_Z hz (hD2 (π.subset_Z_left hz))
  exact_mod_cast hcard_pos

/-- For an arc `M = arcAt N a L` with `3 ≤ N` and `3 ≤ L`, `1 ≤ mechPhiE` at the all-ones state.
-/
theorem one_le_mechPhiE_arc {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : ZMod N) {L : ℕ} (hL : 3 ≤ L) :
    (1 : ℝ) ≤ InformationTheory.mechPhiE (circNet N) (arcAt N a L) (fun _ ↦ true) :=
  (one_le_mechPhiEffectPurview_arc hN a hL).trans
    (InformationTheory.mechPhiEffectPurview_le_mechPhiE (circNet N) (arcAt N a L) (fun _ ↦ true)
      (interiorUnits N (arcAt N a L)))

/-- Necessary structural conditions on `interiorUnits N M` when `0 < mechPhiE` at the all-ones
state: `interiorUnits N M` is nonempty, covers `M` via windows, and admits no nontrivial partition
with disjoint window unions. -/
theorem interior_irreducible_of_pos_mechPhiE {N : ℕ} [NeZero N] (hN : 3 ≤ N) (M : Finset (ZMod N))
    (hpos : 0 < InformationTheory.mechPhiE (circNet N) M (fun _ ↦ true)) :
    (interiorUnits N M).Nonempty ∧
    (interiorUnits N M).biUnion (circWindow N) = M ∧
    ∀ A B : Finset (ZMod N),
      Disjoint A B → A ∪ B = interiorUnits N M → A.Nonempty → B.Nonempty →
      ¬ Disjoint (A.biUnion (circWindow N)) (B.biUnion (circWindow N)) := by
  rw [InformationTheory.mechPhiE_def, Finset.lt_sup'_iff] at hpos
  obtain ⟨Z, _, hZ_pos⟩ := hpos
  have hne : Nonempty (InformationTheory.MechBipartition M Z) :=
    nonempty_mechBipartition_of_pos_mechPhiEffectPurview (circNet N) M (fun _ ↦ true) Z hZ_pos
  let D := interiorUnits N M
  have hD_ne : D.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨π⟩ := hne
    have hle := InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π
    rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN] at hle
    have hzero : ((Z ∩ interiorUnits N M) \ partEffectDetSet π).card = 0 := by
      change ((Z ∩ D) \ partEffectDetSet π).card = 0; simp [hemp]
    rw [hzero, Nat.cast_zero, mul_zero] at hle; linarith
  have hD_cover : D.biUnion (circWindow N) = M := by
    refine Finset.Subset.antisymm (fun w hw ↦ ?_) (fun w₀ hw₀ ↦ ?_)
    · obtain ⟨z, hzD, hwz⟩ := Finset.mem_biUnion.1 hw
      exact (mem_interiorUnits_iff N M z).1 hzD hwz
    · by_contra hnot_cov
      have hM1_ne_or_Z1 : (M \ {w₀}).Nonempty ∨ Z.Nonempty := by
        by_cases hZ_ne : Z.Nonempty
        · exact Or.inr hZ_ne
        · rw [Finset.not_nonempty_iff_eq_empty] at hZ_ne; subst hZ_ne
          rw [InformationTheory.mechPhiEffectPurview_empty] at hZ_pos
          exact absurd hZ_pos (lt_irrefl 0)
      let π : InformationTheory.MechBipartition M Z :=
        { M₁ := M \ {w₀}, M₂ := {w₀}, Z₁ := Z, Z₂ := ∅,
          disjoint_M := Finset.disjoint_left.2 fun x hx1 hx2 ↦ (Finset.mem_sdiff.1 hx1).2 hx2,
          union_M := Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.2 hw₀),
          disjoint_Z := Finset.disjoint_empty_right Z, union_Z := Finset.union_empty Z,
          nonempty_left := hM1_ne_or_Z1, nonempty_right := Or.inl (Finset.singleton_nonempty w₀) }
      have hle := InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π
      rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN] at hle
      have hsub : Z ∩ D ⊆ partEffectDetSet π := by
        intro z hz; rw [Finset.mem_inter] at hz; rw [partEffectDetSet, Finset.mem_union]
        left; rw [Finset.mem_inter, mem_interiorUnits_iff]
        refine ⟨hz.1, fun w hw ↦ Finset.mem_sdiff.2 ⟨(mem_interiorUnits_iff N M z).1 hz.2 hw, ?_⟩⟩
        rw [Finset.mem_singleton]; rintro rfl; exact hnot_cov (Finset.mem_biUnion.2 ⟨z, hz.2, hw⟩)
      have hemp : (Z ∩ D) \ partEffectDetSet π = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hsub
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hle; linarith
  refine ⟨hD_ne, hD_cover, fun A B hAB_disj hAB_union hA_ne hB_ne hwin_disj ↦ ?_⟩
  let MA := A.biUnion (circWindow N)
  let MB := B.biUnion (circWindow N)
  have hM_union : MA ∪ MB = M := by
    change A ∪ B = D at hAB_union; rw [← hD_cover, ← hAB_union, Finset.union_biUnion]
  let π : InformationTheory.MechBipartition M Z :=
    { M₁ := MA, M₂ := MB, Z₁ := Z ∩ A, Z₂ := Z \ A,
      disjoint_M := hwin_disj, union_M := hM_union,
      disjoint_Z := Finset.disjoint_left.2 fun x hx1 hx2 ↦
        (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2,
      union_Z := by ext x; by_cases hx : x ∈ A <;> simp,
      nonempty_left := Or.inl ⟨hA_ne.choose, Finset.mem_biUnion.2
        ⟨hA_ne.choose, hA_ne.choose_spec, by simp⟩⟩,
      nonempty_right := Or.inl ⟨hB_ne.choose, Finset.mem_biUnion.2
        ⟨hB_ne.choose, hB_ne.choose_spec, by simp⟩⟩ }
  have hle := InformationTheory.mechPhiEffectPurview_le (circNet N) M (fun _ ↦ true) Z π
  rw [intrinsicDiff_mechEffectRep_circNet_allOnes hN] at hle
  have hsub : Z ∩ D ⊆ partEffectDetSet π := by
    intro z hz; rw [Finset.mem_inter] at hz
    have hzAB : z ∈ A ∪ B := hAB_union ▸ hz.2
    rw [partEffectDetSet, Finset.mem_union]
    rcases Finset.mem_union.1 hzAB with hzA | hzB
    · left; rw [Finset.mem_inter, mem_interiorUnits_iff]
      refine ⟨Finset.mem_inter.2 ⟨hz.1, hzA⟩, fun w hw ↦ Finset.mem_biUnion.2 ⟨z, hzA, hw⟩⟩
    · right; rw [Finset.mem_inter, mem_interiorUnits_iff]
      refine ⟨Finset.mem_sdiff.2 ⟨hz.1, fun hzA ↦ Finset.disjoint_left.1 hAB_disj hzA hzB⟩,
        fun w hw ↦ Finset.mem_biUnion.2 ⟨z, hzB, hw⟩⟩
  have hemp : (Z ∩ D) \ partEffectDetSet π = ∅ := Finset.sdiff_eq_empty_iff_subset.2 hsub
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hle; linarith

end Papers.arxiv_2610_02219
