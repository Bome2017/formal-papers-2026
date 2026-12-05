module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Eğecioğlu, Collier Gaiser, Mei Yin,
   "Pattern avoidance in permutations and their rotations", arXiv:2607.20750 (v1),
   https://arxiv.org/abs/2607.20750v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20750.Defs

/-!
# Avoiding Rotational 3-Chains and Circular Pattern Avoidance

Formalization of Section 4 (and Section 1 circular-avoidance results for length-3 patterns) of
`arXiv:2607.20750v1` under standard Lean axioms: rotational duality, singleton circular-avoidance
sets `Av_n[123] = {[(n, ..., 1)]}` and `Av_n[321] = {[(1, ..., n)]}`, linear `5n - 10` enumeration
for `q ∈ {123, 321, 213, 231}`, and quadratic `(n + 7)(n - 2) / 2` enumeration for `q ∈ {312, 132}`
separating length-3 self-rotational chains into two Wilf-equivalence classes.

## Main declarations

- Rotational duality: `exists_posRot_containsPattern_iff`,
  `circularContainsPattern_circularOrbit_iff`, `forall_posRot_avoidsPattern_iff`,
  `not_circularContainsPattern_circularOrbit_iff`.
- Circular avoidance: `avoids_perm123_perm231_perm312_iff`, `avoids_perm321_perm213_perm132_iff`,
  `avoids_all_patternPosRot_decr_iff`, `avoids_all_patternPosRot_incr_iff`,
  `circularAvoidsFinset_perm123`, `circularAvoidsFinset_perm321`,
  `card_circularAvoidsFinset_eq_one_of_size_three`.
- Linear `5n - 10`: `card_posRot3ChainFinset_123_231_312`, `card_posRot3ChainFinset_321_213_132`,
  `card_posRot3ChainFinset_213_132_321`, `card_posRot3ChainFinset_231_312_123`,
  `card_posRotSelfChainFinset_linear`.
- Quadratic `(n + 7)(n - 2) / 2` & Wilf dichotomy: `two_mul_card_posRot3ChainFinset_312_123_231`,
  `card_posRot3ChainFinset_312_123_231`, `two_mul_card_posRot3ChainFinset_132_321_213`,
  `card_posRot3ChainFinset_132_321_213`, `two_mul_card_posRotSelfChainFinset_quadratic`,
  `card_posRotSelfChainFinset_quadratic`, `posRotSelfChain_wilfEquiv_iff_of_size_three`.

## Source correspondence

Sections 1 and 4 of `Rotations_7-22-2026.tex` (`arXiv:2607.20750v1`):
- Section 1 (`\label{Section:Intro}`, lines 99–104): `circularAvoidsFinset_perm123`,
  `circularAvoidsFinset_perm321`, `card_circularAvoidsFinset_eq_one_of_size_three`.
- Section 4 (`\label{Section:Rot3Chain}`, lines 365–501): Lemma 4.1
  (`exists_posRot_containsPattern_iff`, `circularContainsPattern_circularOrbit_iff`), Lemma 4.2
  (`avoids_perm123_perm231_perm312_iff`, `avoids_all_patternPosRot_decr_iff`,
  `avoids_all_patternPosRot_incr_iff`), Theorem 4.3 (`card_posRot3ChainFinset_123_231_312`,
  `card_posRotSelfChainFinset_linear`, `posRot3ChainFinset_three_perm123`), and Theorem 4.4
  (`two_mul_card_posRot3ChainFinset_312_123_231`, `card_posRot3ChainFinset_312_123_231`,
  `card_posRotSelfChainFinset_quadratic`, `posRotSelfChain_wilfEquiv_iff_of_size_three`,
  `posRot3ChainFinset_three_perm312`, `card_posRotSelfChainFinset_four_linear_and_quadratic`).

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2607_20750
section RotationalDuality

private lemma strictMono_lt_iff_val_lt_card {m : ℕ} {g : Fin m → ℕ} (hg : StrictMono g) (T : ℕ)
    (i : Fin m) :
    g i < T ↔ i.val < (Finset.univ.filter fun x : Fin m ↦ g x < T).card := by
  set S := Finset.univ.filter fun x : Fin m ↦ g x < T
  constructor
  · intro hi
    let emb : Fin (i.val + 1) ↪ Fin m :=
      ⟨fun t ↦ ⟨t.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
    have hsub : Finset.univ.map emb ⊆ S := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨t, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hg.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp t.isLt))).trans_lt hi⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega
  · intro hlt; by_contra hge
    have hT : T ≤ g i := Nat.le_of_not_lt hge
    let emb : Fin i.val ↪ Fin m :=
      ⟨fun t ↦ ⟨t.val, t.isLt.trans i.isLt⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
    have hsub : S ⊆ Finset.univ.map emb := fun x hx ↦ by
      have hxlt : g x < g i := (Finset.mem_filter.mp hx).2.trans_le hT
      have hxi : x < i := by by_contra hle; exact not_lt_of_ge (hg.monotone (not_lt.mp hle)) hxlt
      exact Finset.mem_map.mpr ⟨⟨x.val, hxi⟩, Finset.mem_univ _, rfl⟩
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- A positive rotation of `p` contains `q` as a pattern if and only if `p` contains a positive
rotation of `q` as a pattern. -/
theorem exists_posRot_containsPattern_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (q : PatternPerm) :
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ (posRot p k).ContainsPattern q) ↔
      (∃ j, 1 ≤ j ∧ j ≤ q.size ∧ p.ContainsPattern (patternPosRot q j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun ⟨k, hk1, hkn, _⟩ ↦ by omega,
      fun ⟨_, _, _, hc⟩ ↦ absurd hc (Equiv.Perm.not_containsPattern_zero p _)⟩
  set m := q.size; have hm : 0 < m := q.size_pos
  constructor
  · rintro ⟨k, hk1, hkn, hc⟩
    obtain ⟨e, hiso⟩ := (Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ _).mp hc
    set s := k - 1; have hs : s < n := by omega
    have hiso' : IsOrderIsomorphic (fun i ↦ p ((finRotate n ^ s) (e i))) q.perm := by
      simpa only [posRot_def, Equiv.Perm.mul_apply] using hiso
    let S := Finset.univ.filter fun i : Fin m ↦ (e i).val < n - s; let c := S.card
    have hc_le : c ≤ m := by
      simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
    have hc_iff : ∀ i : Fin m, (e i).val < n - s ↔ i.val < c :=
      strictMono_lt_iff_val_lt_card (Fin.val_strictMono.comp e.strictMono) (n - s)
    by_cases hcm : c = m
    · refine ⟨1, le_rfl, hm, ?_⟩
      rw [patternPosRot_one, Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      let g : Fin m → Fin n := fun i ↦ (finRotate n ^ s) (e i)
      have hg_val : ∀ i : Fin m, (g i).val = (e i).val + s := fun i ↦ by
        have hilt : (e i).val < n - s := (hc_iff i).mpr (by rw [show c = m from hcm]; exact i.isLt)
        rw [val_finRotate_pow hn s (e i), Nat.mod_eq_of_lt (by omega)]
      refine ⟨OrderEmbedding.ofStrictMono g fun a b hab ↦ ?_, hiso'⟩
      rw [Fin.lt_def, hg_val a, hg_val b]; have : (e a).val < (e b).val := e.strictMono hab; omega
    · have hclt : c < m := lt_of_le_of_ne hc_le hcm
      refine ⟨c + 1, by omega, by omega, ?_⟩
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      let r : Equiv.Perm (Fin m) := finRotate m ^ c
      let g : Fin m → Fin n := fun t ↦ (finRotate n ^ s) (e (r t))
      have hr_lt : ∀ t : Fin m, t.val < m - c → (r t).val = t.val + c := fun t ht ↦ by
        rw [val_finRotate_pow hm c t, Nat.mod_eq_of_lt (by omega)]
      have hr_ge : ∀ t : Fin m, m - c ≤ t.val → (r t).val = t.val + c - m := fun t ht ↦ by
        rw [val_finRotate_pow hm c t]
        conv_lhs => rw [show t.val + c = m + (t.val + c - m) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hg_lt : ∀ t : Fin m, t.val < m - c →
          (g t).val = (e (r t)).val + s - n ∧ (g t).val < s := fun t ht ↦ by
        have hrt : c ≤ (r t).val := by rw [hr_lt t ht]; omega
        have he_ge : n - s ≤ (e (r t)).val := by have := mt (hc_iff (r t)).mp (by omega); omega
        have hval : (g t).val = (e (r t)).val + s - n := by
          rw [val_finRotate_pow hn s (e (r t))]
          conv_lhs => rw [show (e (r t)).val + s = n + ((e (r t)).val + s - n) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (e (r t)).isLt; omega)]
        exact ⟨hval, by have := (e (r t)).isLt; omega⟩
      have hg_ge : ∀ t : Fin m, m - c ≤ t.val →
          (g t).val = (e (r t)).val + s ∧ s ≤ (g t).val := fun t ht ↦ by
        have he_lt : (e (r t)).val < n - s := (hc_iff (r t)).mpr (by rw [hr_ge t ht]; omega)
        have hval : (g t).val = (e (r t)).val + s := by
          rw [val_finRotate_pow hn s (e (r t)), Nat.mod_eq_of_lt (by omega)]
        exact ⟨hval, by omega⟩
      have hg_mono : StrictMono g := fun a b hab ↦ by
        rw [Fin.lt_def]
        by_cases ha : a.val < m - c
        · by_cases hb : b.val < m - c
          · have hrab : r a < r b := by
              rw [Fin.lt_def, hr_lt a ha, hr_lt b hb]; exact Nat.add_lt_add_right hab c
            have heab : (e (r a)).val < (e (r b)).val := e.strictMono hrab
            have ha_ge : n - s ≤ (e (r a)).val := by
              have hrt : c ≤ (r a).val := by rw [hr_lt a ha]; omega
              have := mt (hc_iff (r a)).mp (by omega); omega
            rw [(hg_lt a ha).1, (hg_lt b hb).1]; omega
          · exact (hg_lt a ha).2.trans_le (hg_ge b (Nat.le_of_not_lt hb)).2
        · have ha' : m - c ≤ a.val := Nat.le_of_not_lt ha
          have hb' : m - c ≤ b.val := ha'.trans (le_of_lt hab)
          have hrab : r a < r b := by
            rw [Fin.lt_def, hr_ge a ha', hr_ge b hb']; have : a.val < b.val := hab; omega
          have heab : (e (r a)).val < (e (r b)).val := e.strictMono hrab
          rw [(hg_ge a ha').1, (hg_ge b hb').1]; omega
      refine ⟨OrderEmbedding.ofStrictMono g hg_mono, ?_⟩
      change IsOrderIsomorphic (fun t ↦ p (g t)) (patternPosRot q (c + 1)).perm
      rw [perm_patternPosRot, posRot_def, Nat.add_sub_cancel]; exact hiso'.comp r
  · rintro ⟨j, hj1, hjm, hc⟩
    by_cases hj_one : j = 1
    · subst hj_one; rw [patternPosRot_one] at hc
      exact ⟨1, le_rfl, hn, by simpa only [posRot_one] using hc⟩
    · have hj2 : 2 ≤ j := by omega
      obtain ⟨e, hiso⟩ := (Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ _).mp hc
      change Fin m ↪o Fin n at e
      rw [perm_patternPosRot, posRot_def] at hiso
      let i₀ : Fin m := ⟨m - (j - 1), by omega⟩
      let s := (e i₀).val
      have hs : s < n := (e i₀).isLt
      let u : Fin m → Fin m := fun r ↦ ((finRotate m)⁻¹ ^ (j - 1)) r
      let g : Fin m → Fin n := fun r ↦ ((finRotate n)⁻¹ ^ s) (e (u r))
      have hu_lt : ∀ r : Fin m, r.val < j - 1 → (u r).val = r.val + (m - (j - 1)) := fun r hr ↦ by
        rw [val_finRotate_inv_pow hm (j - 1) r, Nat.mod_eq_of_lt (by omega : j - 1 < m),
          Nat.mod_eq_of_lt (by omega)]
      have hu_ge : ∀ r : Fin m, j - 1 ≤ r.val → (u r).val = r.val - (j - 1) := fun r hr ↦ by
        rw [val_finRotate_inv_pow hm (j - 1) r, Nat.mod_eq_of_lt (by omega : j - 1 < m)]
        conv_lhs => rw [show r.val + (m - (j - 1)) = m + (r.val - (j - 1)) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hg_lt : ∀ r : Fin m, r.val < j - 1 →
          (g r).val = (e (u r)).val - s ∧ (g r).val < n - s := fun r hr ↦ by
        have he_ge : s ≤ (e (u r)).val :=
          e.monotone (Fin.le_def.mpr (by rw [hu_lt r hr]; dsimp [i₀]; omega))
        have hval : (g r).val = (e (u r)).val - s := by
          rw [val_finRotate_inv_pow hn s (e (u r)), Nat.mod_eq_of_lt hs]
          conv_lhs => rw [show (e (u r)).val + (n - s) = n + ((e (u r)).val - s) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (e (u r)).isLt; omega)]
        exact ⟨hval, by have := (e (u r)).isLt; omega⟩
      have hg_ge : ∀ r : Fin m, j - 1 ≤ r.val →
          (g r).val = (e (u r)).val + (n - s) ∧ n - s ≤ (g r).val := fun r hr ↦ by
        have he_lt : (e (u r)).val < s :=
          e.strictMono (Fin.lt_def.mpr (by rw [hu_ge r hr]; dsimp [i₀]; omega))
        have hval : (g r).val = (e (u r)).val + (n - s) := by
          rw [val_finRotate_inv_pow hn s (e (u r)), Nat.mod_eq_of_lt hs,
            Nat.mod_eq_of_lt (by omega)]
        exact ⟨hval, by omega⟩
      have hg_mono : StrictMono g := fun a b hab ↦ by
        rw [Fin.lt_def]
        by_cases ha : a.val < j - 1
        · by_cases hb : b.val < j - 1
          · have huab : u a < u b := by
              rw [Fin.lt_def, hu_lt a ha, hu_lt b hb]; exact Nat.add_lt_add_right hab _
            have heab : (e (u a)).val < (e (u b)).val := e.strictMono huab
            have ha_ge : s ≤ (e (u a)).val :=
              e.monotone (Fin.le_def.mpr (by rw [hu_lt a ha]; dsimp [i₀]; omega))
            rw [(hg_lt a ha).1, (hg_lt b hb).1]; omega
          · exact (hg_lt a ha).2.trans_le (hg_ge b (Nat.le_of_not_lt hb)).2
        · have ha' : j - 1 ≤ a.val := Nat.le_of_not_lt ha
          have hb' : j - 1 ≤ b.val := ha'.trans (le_of_lt hab)
          have huab : u a < u b := by
            rw [Fin.lt_def, hu_ge a ha', hu_ge b hb']; have : a.val < b.val := hab; omega
          have heab : (e (u a)).val < (e (u b)).val := e.strictMono huab
          rw [(hg_ge a ha').1, (hg_ge b hb').1]; omega
      refine ⟨s + 1, by omega, by omega, ?_⟩
      rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono g hg_mono, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
      have hlhs : ∀ x : Fin m, posRot p (s + 1) (g x) = p (e (u x)) := fun x ↦ by
        rw [posRot_def, Nat.add_sub_cancel, Equiv.Perm.mul_apply]; congr 1
        change ((finRotate n ^ s * (finRotate n)⁻¹ ^ s) (e (u x))) = e (u x)
        rw [inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
      have hrhs : ∀ x : Fin m, (q.perm * finRotate m ^ (j - 1)) (u x) = q.perm x := fun x ↦ by
        rw [Equiv.Perm.mul_apply]; congr 1
        change ((finRotate m ^ (j - 1) * (finRotate m)⁻¹ ^ (j - 1)) x) = x
        rw [inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
      change posRot p (s + 1) (g a) < posRot p (s + 1) (g b) ↔ q.perm a < q.perm b
      rw [hlhs a, hlhs b, ← hrhs a, ← hrhs b]
      exact (isOrderIsomorphic_def _ _).mp hiso (u a) (u b)

/-- The circular permutation `[p]` contains `q` as a pattern if and only if `p` contains a positive
rotation of `q` as a pattern. -/
theorem circularContainsPattern_circularOrbit_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    CircularContainsPattern (circularOrbit p) q ↔
      ∃ j, 1 ≤ j ∧ j ≤ q.size ∧ p.ContainsPattern (patternPosRot q j) := by
  rw [circularContainsPattern_iff, ← exists_posRot_containsPattern_iff]
  exact ⟨fun ⟨_, hp', hc⟩ ↦ by rcases mem_circularOrbit.mp hp' with ⟨k, hk1, hkn, rfl⟩; exact
    ⟨k, hk1, hkn, hc⟩, fun ⟨k, hk1, hkn, hc⟩ ↦ ⟨posRot p k, posRot_mem_circularOrbit p hk1 hkn, hc⟩⟩

/-- Every positive rotation of `p` avoids `q` if and only if `p` avoids every positive rotation of
`q`. -/
theorem forall_posRot_avoidsPattern_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (q : PatternPerm) :
    (∀ k, 1 ≤ k → k ≤ n → (posRot p k).AvoidsPattern q) ↔
      (∀ j, 1 ≤ j → j ≤ q.size → p.AvoidsPattern (patternPosRot q j)) := by
  have h := (exists_posRot_containsPattern_iff p q).not
  simp only [not_exists, not_and, ← Equiv.Perm.avoidsPattern_iff] at h; exact h

/-- The circular permutation `[p]` avoids `q` if and only if `p` avoids every positive rotation of
`q`. -/
theorem not_circularContainsPattern_circularOrbit_iff {n : ℕ} (p : Equiv.Perm (Fin n))
    (q : PatternPerm) :
    ¬ CircularContainsPattern (circularOrbit p) q ↔
      ∀ j, 1 ≤ j → j ≤ q.size → p.AvoidsPattern (patternPosRot q j) := by
  have h := (circularContainsPattern_circularOrbit_iff p q).not
  simp only [not_exists, not_and, ← Equiv.Perm.avoidsPattern_iff] at h; exact h

end RotationalDuality

/-! ### 2. Permutations avoiding all rotations of a length-3 pattern and `Av_n[q]` -/

section CircularAvoidanceThree

private lemma lt_max_of_ne {n : ℕ} (hn : 1 ≤ n) {x : Fin n} (hx : x ≠ ⟨n - 1, by omega⟩) :
    x < ⟨n - 1, by omega⟩ := by
  have hval : x.val ≠ n - 1 := fun h ↦ hx (Fin.ext h)
  have hlt := x.isLt; exact Fin.lt_def.mpr (by dsimp; omega)

private lemma eq_revPerm_of_zero_eq_max_of_avoids_perm312 {n : ℕ} (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin n)) (hp0 : p ⟨0, hn⟩ = ⟨n - 1, by omega⟩)
    (h312 : p.AvoidsPattern PatternPerm.perm312) :
    p = Fin.revPerm := by
  have hanti : ∀ i j : Fin n, i < j → p j < p i := fun i j hij ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0; subst hi_eq
      have hj_ne : p j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hij.ne' (p.injective (h.trans hp0.symm))
      simpa only [hp0] using lt_max_of_ne hn hj_ne
    · have h0i : (⟨0, hn⟩ : Fin n) < i := Fin.lt_def.mpr (by dsimp; omega)
      have hj0 : p j < p ⟨0, hn⟩ := by
        have hj_ne : p j ≠ ⟨n - 1, by omega⟩ :=
          fun h ↦ (h0i.trans hij).ne' (p.injective (h.trans hp0.symm))
        simpa only [hp0] using lt_max_of_ne hn hj_ne
      rcases lt_trichotomy (p j) (p i) with hlt | heq | hgt
      · exact hlt
      · exact absurd (p.injective heq) hij.ne'
      · exact absurd ⟨hgt, hj0⟩
          ((Equiv.Perm.avoidsPattern_perm312_iff p).mp h312 ⟨0, hn⟩ i j h0i hij)
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
    ((isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_)
  have hrev : (Fin.revPerm a < Fin.revPerm b) ↔ b < a := by
    change a.rev < b.rev ↔ b < a
    simp only [Fin.lt_def, Fin.val_rev]; have := a.isLt; have := b.isLt; omega
  rw [hrev]
  refine ⟨fun hab ↦ ?_, fun hba ↦ hanti b a hba⟩
  rcases lt_trichotomy b a with hlt | rfl | hgt
  · exact hlt
  · exact absurd hab (lt_irrefl _)
  · exact absurd (hanti a b hgt) (not_lt_of_gt hab)

/-- For `1 ≤ n`, a permutation `p : Equiv.Perm (Fin n)` avoids `123`, `231`, and `312` if and only
if `p` belongs to the circular orbit of the decreasing permutation `Fin.revPerm`. -/
theorem avoids_perm123_perm231_perm312_iff {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (p.AvoidsPattern PatternPerm.perm123 ∧
      p.AvoidsPattern PatternPerm.perm231 ∧
      p.AvoidsPattern PatternPerm.perm312) ↔
      p ∈ circularOrbit (Fin.revPerm : Equiv.Perm (Fin n)) := by
  constructor
  · rintro ⟨h123, h231, h312⟩
    have hall : ∀ j, 1 ≤ j → j ≤ PatternPerm.perm312.size →
        p.AvoidsPattern (patternPosRot PatternPerm.perm312 j) := fun j hj1 hj3 ↦ by
      rw [PatternPerm.size_perm312] at hj3
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;> simpa
    have hrot := (forall_posRot_avoidsPattern_iff p PatternPerm.perm312).mpr hall
    let m : Fin n := p.symm ⟨n - 1, by omega⟩
    let p' := posRot p (m.val + 1)
    have hp'0 : p' ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
      rw [posRot_apply_of_lt p (by have := m.isLt; dsimp; omega)]; simp [m]
    have hp'_eq : p' = Fin.revPerm := eq_revPerm_of_zero_eq_max_of_avoids_perm312 hn p' hp'0
      (hrot (m.val + 1) (by omega) (by have := m.isLt; omega))
    exact (circularOrbit_eq_iff hn).mp (by rw [← hp'_eq, circularOrbit_posRot])
  · rw [mem_circularOrbit]
    rintro ⟨k, _, _, rfl⟩
    exact ⟨posRot_revPerm_avoidsPattern_perm123 n k,
      posRot_revPerm_avoidsPattern_perm231 n k,
      posRot_revPerm_avoidsPattern_perm312 n k⟩

private lemma permComplement_mem_circularOrbit_iff {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    permComplement p ∈ circularOrbit q ↔ p ∈ circularOrbit (permComplement q) := by
  simp only [mem_circularOrbit]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg permComplement h
    rwa [permComplement_posRot, permComplement_permComplement] at hc
  · subst h; rw [← permComplement_posRot, permComplement_permComplement]

/-- For `1 ≤ n`, a permutation `p : Equiv.Perm (Fin n)` avoids `321`, `213`, and `132` if and only
if `p` belongs to the circular orbit of the increasing permutation `1`. -/
theorem avoids_perm321_perm213_perm132_iff {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    (p.AvoidsPattern PatternPerm.perm321 ∧
      p.AvoidsPattern PatternPerm.perm213 ∧
      p.AvoidsPattern PatternPerm.perm132) ↔
      p ∈ circularOrbit (1 : Equiv.Perm (Fin n)) := by
  have h := avoids_perm123_perm231_perm312_iff hn (permComplement p)
  rw [avoidsPattern_permComplement_iff, PatternPerm.complement_perm123,
    avoidsPattern_permComplement_iff, PatternPerm.complement_perm231,
    avoidsPattern_permComplement_iff, PatternPerm.complement_perm312,
    permComplement_mem_circularOrbit_iff, permComplement_revPerm] at h
  exact h

/-- For `1 ≤ n` and `q ∈ {123, 231, 312}`, `p` avoids all positive rotations of `q` if and only if
`p` is a rotation of the decreasing permutation `Fin.revPerm`. -/
theorem avoids_all_patternPosRot_decr_iff {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm123, PatternPerm.perm231, PatternPerm.perm312} :
      Finset PatternPerm))
    (p : Equiv.Perm (Fin n)) :
    (∀ j, 1 ≤ j → j ≤ 3 → p.AvoidsPattern (patternPosRot q j)) ↔
      p ∈ circularOrbit (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [← avoids_perm123_perm231_perm312_iff hn p]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  have hj_cases : ∀ j, 1 ≤ j → j ≤ 3 → j = 1 ∨ j = 2 ∨ j = 3 := fun _ _ _ ↦ by omega
  rcases hq with rfl | rfl | rfl
  · exact ⟨fun h ↦ ⟨by simpa using h 1 le_rfl (by decide),
      by simpa using h 2 (by decide) (by decide), by simpa using h 3 (by decide) le_rfl⟩,
      fun ⟨h1, h2, h3⟩ j hj1 hj3 ↦ by rcases hj_cases j hj1 hj3 with rfl | rfl | rfl <;> simpa⟩
  · exact ⟨fun h ↦ ⟨by simpa using h 3 (by decide) le_rfl,
      by simpa using h 1 le_rfl (by decide), by simpa using h 2 (by decide) (by decide)⟩,
      fun ⟨h1, h2, h3⟩ j hj1 hj3 ↦ by rcases hj_cases j hj1 hj3 with rfl | rfl | rfl <;> simpa⟩
  · exact ⟨fun h ↦ ⟨by simpa using h 2 (by decide) (by decide),
      by simpa using h 3 (by decide) le_rfl, by simpa using h 1 le_rfl (by decide)⟩,
      fun ⟨h1, h2, h3⟩ j hj1 hj3 ↦ by rcases hj_cases j hj1 hj3 with rfl | rfl | rfl <;> simpa⟩

/-- For `1 ≤ n` and `q ∈ {321, 213, 132}`, `p` avoids all positive rotations of `q` if and only if
`p` is a rotation of the increasing permutation `1`. -/
theorem avoids_all_patternPosRot_incr_iff {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm321, PatternPerm.perm213, PatternPerm.perm132} :
      Finset PatternPerm))
    (p : Equiv.Perm (Fin n)) :
    (∀ j, 1 ≤ j → j ≤ 3 → p.AvoidsPattern (patternPosRot q j)) ↔
      p ∈ circularOrbit (1 : Equiv.Perm (Fin n)) := by
  have hqc : q.complement ∈ ({PatternPerm.perm123, PatternPerm.perm231, PatternPerm.perm312} :
      Finset PatternPerm) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl | rfl <;> simp
  have h := avoids_all_patternPosRot_decr_iff hn hqc (permComplement p)
  rw [permComplement_mem_circularOrbit_iff, permComplement_revPerm] at h
  refine (forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_).trans h
  rw [← patternComplement_patternPosRot, avoidsPattern_permComplement_iff,
    PatternPerm.complement_complement]

private lemma circularAvoidsFinset_eq_singleton_of_iff {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hsz : q.size = 3) (p₀ : Equiv.Perm (Fin n))
    (hiff : ∀ p : Equiv.Perm (Fin n),
      (∀ j, 1 ≤ j → j ≤ 3 → p.AvoidsPattern (patternPosRot q j)) ↔ p ∈ circularOrbit p₀) :
    circularAvoidsFinset n q = {circularOrbit p₀} := by
  ext C; rw [mem_circularAvoidsFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨p, rfl⟩, hno⟩
    rw [not_circularContainsPattern_circularOrbit_iff, hsz, hiff p] at hno
    exact ((circularOrbit_eq_iff hn).mpr hno).symm
  · rintro rfl
    refine ⟨⟨p₀, rfl⟩, ?_⟩
    rw [not_circularContainsPattern_circularOrbit_iff, hsz, hiff p₀]
    exact self_mem_circularOrbit hn p₀

/-- For `1 ≤ n` and `q ∈ {123, 231, 312}`, the only circular permutation of length `n` avoiding `q`
is the circular orbit of `Fin.revPerm`. -/
theorem circularAvoidsFinset_eq_singleton_revPerm {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm123, PatternPerm.perm231, PatternPerm.perm312} :
      Finset PatternPerm)) :
    circularAvoidsFinset n q = {circularOrbit (Fin.revPerm : Equiv.Perm (Fin n))} :=
  circularAvoidsFinset_eq_singleton_of_iff hn
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    Fin.revPerm (avoids_all_patternPosRot_decr_iff hn hq)

/-- For `1 ≤ n` and `q ∈ {321, 213, 132}`, the only circular permutation of length `n` avoiding `q`
is the circular orbit of the identity permutation `1`. -/
theorem circularAvoidsFinset_eq_singleton_one {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm321, PatternPerm.perm213, PatternPerm.perm132} :
      Finset PatternPerm)) :
    circularAvoidsFinset n q = {circularOrbit (1 : Equiv.Perm (Fin n))} :=
  circularAvoidsFinset_eq_singleton_of_iff hn
    (by simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
    1 (avoids_all_patternPosRot_incr_iff hn hq)

/-- For `1 ≤ n`, `Av_n[123]` consists solely of the circular orbit `[(n, n - 1, ..., 1)]`. -/
theorem circularAvoidsFinset_perm123 {n : ℕ} (hn : 1 ≤ n) :
    circularAvoidsFinset n PatternPerm.perm123 =
      {circularOrbit (Fin.revPerm : Equiv.Perm (Fin n))} :=
  circularAvoidsFinset_eq_singleton_revPerm hn (by simp)

/-- For `1 ≤ n`, `Av_n[321]` consists solely of the circular orbit `[(1, 2, ..., n)]`. -/
theorem circularAvoidsFinset_perm321 {n : ℕ} (hn : 1 ≤ n) :
    circularAvoidsFinset n PatternPerm.perm321 =
      {circularOrbit (1 : Equiv.Perm (Fin n))} :=
  circularAvoidsFinset_eq_singleton_one hn (by simp)

/-- Every pattern `q` of length `3` is avoided by exactly one circular permutation of length
`n ≥ 1`. -/
theorem card_circularAvoidsFinset_eq_one_of_size_three {n : ℕ} (hn : 1 ≤ n) {q : PatternPerm}
    (hq : q.size = 3) :
    (circularAvoidsFinset n q).card = 1 := by
  rcases PatternPerm.eq_of_size_eq_three hq with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [circularAvoidsFinset_eq_singleton_revPerm hn (by simp), Finset.card_singleton]
  · rw [circularAvoidsFinset_eq_singleton_one hn (by simp), Finset.card_singleton]
  · rw [circularAvoidsFinset_eq_singleton_one hn (by simp), Finset.card_singleton]
  · rw [circularAvoidsFinset_eq_singleton_revPerm hn (by simp), Finset.card_singleton]
  · rw [circularAvoidsFinset_eq_singleton_revPerm hn (by simp), Finset.card_singleton]
  · rw [circularAvoidsFinset_eq_singleton_one hn (by simp), Finset.card_singleton]

end CircularAvoidanceThree

/-! ### 3. Suffix-orbit parametrization of rotational 3-chains -/

section SuffixParametrization

private lemma posRot2_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.val < n - 1) :
    posRot p 2 i = p ⟨i.val + 1, by omega⟩ := posRot_apply_of_lt p (by omega)

private lemma posRot2_last {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    posRot p 2 ⟨n - 1, by omega⟩ = p ⟨0, by omega⟩ := by
  simpa using posRot_apply_of_ge p hn (i := ⟨n - 1, by omega⟩) (by dsimp; omega)

private lemma posRot3_lt {n : ℕ} (p : Equiv.Perm (Fin n)) {i : Fin n} (hi : i.val < n - 2) :
    posRot p 3 i = p ⟨i.val + 2, by omega⟩ := posRot_apply_of_lt p (by omega)

private lemma posRot3_penult {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    posRot p 3 ⟨n - 2, by omega⟩ = p ⟨0, by omega⟩ := by
  simpa using posRot_apply_of_ge p hn (i := ⟨n - 2, by omega⟩) (by dsimp; omega)

private lemma posRot3_last {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    posRot p 3 ⟨n - 1, by omega⟩ = p ⟨1, by omega⟩ := by
  simpa only [show n - 1 - (n - (3 - 1)) = 1 by omega] using
    posRot_apply_of_ge p hn (i := ⟨n - 1, by omega⟩) (by dsimp; omega)

private lemma exists_triple_prefix2 {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (P : Fin n → Fin n → Fin n → Prop) :
    (∃ i j r : Fin n, i < j ∧ j < r ∧ P (p i) (p j) (p r)) ↔
      (∃ c : Fin (n - 2), P (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨c.val + 2, by omega⟩)) ∨
      (∃ b c : Fin (n - 2), b < c ∧
        P (p ⟨0, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) ∨
      (∃ b c : Fin (n - 2), b < c ∧
        P (p ⟨1, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) ∨
      (∃ a b c : Fin (n - 2), a < b ∧ b < c ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) := by
  constructor
  · rintro ⟨i, j, r, hij, hjr, hP⟩
    have hr2 : 2 ≤ r.val := by have : i.val < j.val := hij; have : j.val < r.val := hjr; omega
    let c : Fin (n - 2) := ⟨r.val - 2, by have := r.isLt; omega⟩
    have hc : p ⟨c.val + 2, by omega⟩ = p r := congrArg p (Fin.ext (by dsimp [c]; omega))
    by_cases hj2 : 2 ≤ j.val
    · let b : Fin (n - 2) := ⟨j.val - 2, by have := j.isLt; omega⟩
      have hb : p ⟨b.val + 2, by omega⟩ = p j := congrArg p (Fin.ext (by dsimp [b]; omega))
      have hbc : b < c := Fin.lt_def.mpr (by have : j.val < r.val := hjr; dsimp [b, c]; omega)
      by_cases hi2 : 2 ≤ i.val
      · let a : Fin (n - 2) := ⟨i.val - 2, by have := i.isLt; omega⟩
        have ha : p ⟨a.val + 2, by omega⟩ = p i := congrArg p (Fin.ext (by dsimp [a]; omega))
        have hab : a < b := Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp [a, b]; omega)
        exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, by rwa [ha, hb, hc]⟩))
      · rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
        · have hi : p ⟨0, by omega⟩ = p i := congrArg p (Fin.ext (by dsimp; omega))
          exact Or.inr (Or.inl ⟨b, c, hbc, by rwa [hi, hb, hc]⟩)
        · have hi : p ⟨1, by omega⟩ = p i := congrArg p (Fin.ext (by dsimp; omega))
          exact Or.inr (Or.inr (Or.inl ⟨b, c, hbc, by rwa [hi, hb, hc]⟩))
    · have hij_val : i.val < j.val := hij
      have hi : p ⟨0, by omega⟩ = p i := congrArg p (Fin.ext (by dsimp; omega))
      have hj : p ⟨1, by omega⟩ = p j := congrArg p (Fin.ext (by dsimp; omega))
      exact Or.inl ⟨c, by rwa [hi, hj, hc]⟩
  · rintro (⟨c, hP⟩ | ⟨b, c, hbc, hP⟩ | ⟨b, c, hbc, hP⟩ | ⟨a, b, c, hab, hbc, hP⟩)
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨c.val + 2, by omega⟩,
        Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), hP⟩
    · exact ⟨⟨0, by omega⟩, ⟨b.val + 2, by omega⟩, ⟨c.val + 2, by omega⟩, Fin.lt_def.mpr
        (by dsimp; omega), Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega), hP⟩
    · exact ⟨⟨1, by omega⟩, ⟨b.val + 2, by omega⟩, ⟨c.val + 2, by omega⟩, Fin.lt_def.mpr
        (by dsimp; omega), Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega), hP⟩
    · exact ⟨⟨a.val + 2, by omega⟩, ⟨b.val + 2, by omega⟩, ⟨c.val + 2, by omega⟩,
        Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega),
        Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega), hP⟩

private lemma exists_triple_posRot2 {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (P : Fin n → Fin n → Fin n → Prop) :
    (∃ i j r : Fin n, i < j ∧ j < r ∧ P (posRot p 2 i) (posRot p 2 j) (posRot p 2 r)) ↔
      (∃ b : Fin (n - 2), P (p ⟨1, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨0, by omega⟩)) ∨
      (∃ b c : Fin (n - 2), b < c ∧
        P (p ⟨1, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) ∨
      (∃ a b : Fin (n - 2), a < b ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨0, by omega⟩)) ∨
      (∃ a b c : Fin (n - 2), a < b ∧ b < c ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) := by
  constructor
  · rintro ⟨i, j, r, hij, hjr, hP⟩
    have hj_pos : 1 ≤ j.val := by have : i.val < j.val := hij; omega
    have hj_lt : j.val < n - 1 := by have : j.val < r.val := hjr; have := r.isLt; omega
    let b : Fin (n - 2) := ⟨j.val - 1, by omega⟩
    have hb : posRot p 2 j = p ⟨b.val + 2, by omega⟩ :=
      (posRot2_lt p hj_lt).trans (congrArg p (Fin.ext (by dsimp [b]; omega)))
    by_cases hi0 : i.val = 0
    · have hi : posRot p 2 i = p ⟨1, by omega⟩ :=
        (congrArg (posRot p 2) (Fin.ext (by dsimp; omega) : i = ⟨0, by omega⟩)).trans
          (posRot2_lt p (by dsimp; omega))
      by_cases hr_last : r.val = n - 1
      · have hr : posRot p 2 r = p ⟨0, by omega⟩ :=
          (congrArg (posRot p 2) (Fin.ext (by dsimp; omega) : r = ⟨n - 1, by omega⟩)).trans
            (posRot2_last (by omega) p)
        exact Or.inl ⟨b, by rwa [← hi, ← hb, ← hr]⟩
      · have hr_lt : r.val < n - 1 := by have := r.isLt; omega
        let c : Fin (n - 2) := ⟨r.val - 1, by omega⟩
        have hc : posRot p 2 r = p ⟨c.val + 2, by omega⟩ :=
          (posRot2_lt p hr_lt).trans (congrArg p (Fin.ext (by dsimp [c]; omega)))
        have hbc : b < c := Fin.lt_def.mpr (by have : j.val < r.val := hjr; dsimp [b, c]; omega)
        exact Or.inr (Or.inl ⟨b, c, hbc, by rwa [← hi, ← hb, ← hc]⟩)
    · have hi_lt : i.val < n - 1 := (show i.val < j.val from hij).trans hj_lt
      let a : Fin (n - 2) := ⟨i.val - 1, by omega⟩
      have ha : posRot p 2 i = p ⟨a.val + 2, by omega⟩ :=
        (posRot2_lt p hi_lt).trans (congrArg p (Fin.ext (by dsimp [a]; omega)))
      have hab : a < b := Fin.lt_def.mpr (by have : i.val < j.val := hij; dsimp [a, b]; omega)
      by_cases hr_last : r.val = n - 1
      · have hr : posRot p 2 r = p ⟨0, by omega⟩ :=
          (congrArg (posRot p 2) (Fin.ext (by dsimp; omega) : r = ⟨n - 1, by omega⟩)).trans
            (posRot2_last (by omega) p)
        exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, by rwa [← ha, ← hb, ← hr]⟩))
      · have hr_lt : r.val < n - 1 := by have := r.isLt; omega
        let c : Fin (n - 2) := ⟨r.val - 1, by omega⟩
        have hc : posRot p 2 r = p ⟨c.val + 2, by omega⟩ :=
          (posRot2_lt p hr_lt).trans (congrArg p (Fin.ext (by dsimp [c]; omega)))
        have hbc : b < c := Fin.lt_def.mpr (by have : j.val < r.val := hjr; dsimp [b, c]; omega)
        exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, by rwa [← ha, ← hb, ← hc]⟩))
  · rintro (⟨b, hP⟩ | ⟨b, c, hbc, hP⟩ | ⟨a, b, hab, hP⟩ | ⟨a, b, c, hab, hbc, hP⟩)
    · refine ⟨⟨0, by omega⟩, ⟨b.val + 1, by omega⟩, ⟨n - 1, by omega⟩, Fin.lt_def.mpr
        (by dsimp; omega), Fin.lt_def.mpr (by have := b.isLt; dsimp; omega), ?_⟩
      rwa [posRot2_lt p (by dsimp; omega), posRot2_lt p (by have := b.isLt; dsimp; omega),
        posRot2_last (by omega) p]
    · refine ⟨⟨0, by omega⟩, ⟨b.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩, Fin.lt_def.mpr
        (by dsimp; omega), Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega), ?_⟩
      rwa [posRot2_lt p (by dsimp; omega), posRot2_lt p (by have := b.isLt; dsimp; omega),
        posRot2_lt p (by have := c.isLt; dsimp; omega)]
    · refine ⟨⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩, ⟨n - 1, by omega⟩, Fin.lt_def.mpr
        (by have : a.val < b.val := hab; dsimp; omega),
        Fin.lt_def.mpr (by have := b.isLt; dsimp; omega), ?_⟩
      rwa [posRot2_lt p (by have := a.isLt; dsimp; omega),
        posRot2_lt p (by have := b.isLt; dsimp; omega), posRot2_last (by omega) p]
    · refine ⟨⟨a.val + 1, by omega⟩, ⟨b.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩,
        Fin.lt_def.mpr (by have : a.val < b.val := hab; dsimp; omega),
        Fin.lt_def.mpr (by have : b.val < c.val := hbc; dsimp; omega), ?_⟩
      rwa [posRot2_lt p (by have := a.isLt; dsimp; omega),
        posRot2_lt p (by have := b.isLt; dsimp; omega),
        posRot2_lt p (by have := c.isLt; dsimp; omega)]

private lemma exists_triple_posRot3 {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (P : Fin n → Fin n → Fin n → Prop) :
    (∃ i j r : Fin n, i < j ∧ j < r ∧ P (posRot p 3 i) (posRot p 3 j) (posRot p 3 r)) ↔
      (∃ a : Fin (n - 2), P (p ⟨a.val + 2, by omega⟩) (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)) ∨
      (∃ a b : Fin (n - 2), a < b ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨0, by omega⟩)) ∨
      (∃ a b : Fin (n - 2), a < b ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨1, by omega⟩)) ∨
      (∃ a b c : Fin (n - 2), a < b ∧ b < c ∧
        P (p ⟨a.val + 2, by omega⟩) (p ⟨b.val + 2, by omega⟩) (p ⟨c.val + 2, by omega⟩)) := by
  constructor
  · rintro ⟨i, j, r, hij, hjr, hP⟩
    have hi_lt : i.val < n - 2 := by
      have : i.val < j.val := hij; have : j.val < r.val := hjr; have := r.isLt; omega
    let a : Fin (n - 2) := ⟨i.val, hi_lt⟩
    have ha : posRot p 3 i = p ⟨a.val + 2, by omega⟩ := posRot3_lt p hi_lt
    by_cases hj_lt : j.val < n - 2
    · let b : Fin (n - 2) := ⟨j.val, hj_lt⟩
      have hb : posRot p 3 j = p ⟨b.val + 2, by omega⟩ := posRot3_lt p hj_lt
      have hab : a < b := hij
      by_cases hr_lt : r.val < n - 2
      · let c : Fin (n - 2) := ⟨r.val, hr_lt⟩
        have hc : posRot p 3 r = p ⟨c.val + 2, by omega⟩ := posRot3_lt p hr_lt
        exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hjr, by rwa [← ha, ← hb, ← hc]⟩))
      · have hr_lt_n := r.isLt
        rcases (show r.val = n - 2 ∨ r.val = n - 1 by omega) with hr_pen | hr_last
        · have hr : posRot p 3 r = p ⟨0, by omega⟩ :=
            (congrArg (posRot p 3) (Fin.ext (by dsimp; omega) : r = ⟨n - 2, by omega⟩)).trans
              (posRot3_penult hn p)
          exact Or.inr (Or.inl ⟨a, b, hab, by rwa [← ha, ← hb, ← hr]⟩)
        · have hr : posRot p 3 r = p ⟨1, by omega⟩ :=
            (congrArg (posRot p 3) (Fin.ext (by dsimp; omega) : r = ⟨n - 1, by omega⟩)).trans
              (posRot3_last hn p)
          exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, by rwa [← ha, ← hb, ← hr]⟩))
    · have hjr_val : j.val < r.val := hjr; have hr_lt_n := r.isLt
      have hj : posRot p 3 j = p ⟨0, by omega⟩ :=
        (congrArg (posRot p 3) (Fin.ext (by dsimp; omega) : j = ⟨n - 2, by omega⟩)).trans
          (posRot3_penult hn p)
      have hr : posRot p 3 r = p ⟨1, by omega⟩ :=
        (congrArg (posRot p 3) (Fin.ext (by dsimp; omega) : r = ⟨n - 1, by omega⟩)).trans
          (posRot3_last hn p)
      exact Or.inl ⟨a, by rwa [← ha, ← hj, ← hr]⟩
  · rintro (⟨a, hP⟩ | ⟨a, b, hab, hP⟩ | ⟨a, b, hab, hP⟩ | ⟨a, b, c, hab, hbc, hP⟩)
    · refine ⟨⟨a.val, by have := a.isLt; omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩,
        Fin.lt_def.mpr a.isLt, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
      rwa [posRot3_lt p a.isLt, posRot3_penult hn p, posRot3_last hn p]
    · refine ⟨⟨a.val, by have := a.isLt; omega⟩, ⟨b.val, by have := b.isLt; omega⟩, ⟨n - 2,
        by omega⟩, hab, Fin.lt_def.mpr b.isLt, ?_⟩
      rwa [posRot3_lt p a.isLt, posRot3_lt p b.isLt, posRot3_penult hn p]
    · refine ⟨⟨a.val, by have := a.isLt; omega⟩, ⟨b.val, by have := b.isLt; omega⟩, ⟨n - 1,
        by omega⟩, hab, Fin.lt_def.mpr (by have := b.isLt; dsimp; omega), ?_⟩
      rwa [posRot3_lt p a.isLt, posRot3_lt p b.isLt, posRot3_last hn p]
    · refine ⟨⟨a.val, by have := a.isLt; omega⟩, ⟨b.val, by have := b.isLt; omega⟩, ⟨c.val,
        by have := c.isLt; omega⟩, hab, hbc, ?_⟩
      rwa [posRot3_lt p a.isLt, posRot3_lt p b.isLt, posRot3_lt p c.isLt]

private def skipTwoVal (a b x : ℕ) : ℕ :=
  if x < a then x else if x + 1 < b then x + 1 else x + 2

private def unskipTwoVal (a b y : ℕ) : ℕ :=
  if y < a then y else if y < b then y - 1 else y - 2

private def skipTwo {n : ℕ} (u v : Fin n) (huv : u ≠ v) (x : Fin (n - 2)) : Fin n :=
  ⟨skipTwoVal (min u.val v.val) (max u.val v.val) x.val, by
    have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
    have h1 := u.isLt; have h2 := v.isLt; have h3 := x.isLt
    dsimp [skipTwoVal]; split_ifs <;> omega⟩

private lemma skipTwo_strictMono {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    StrictMono (skipTwo u v huv) :=
  fun _ _ hxy ↦ Fin.lt_def.mpr (by have : _ < _ := hxy; dsimp [skipTwo, skipTwoVal]; split_ifs <;>
    omega)

private lemma skipTwo_ne_left {n : ℕ} (u v : Fin n) (huv : u ≠ v) (x : Fin (n - 2)) :
    skipTwo u v huv x ≠ u := fun h ↦ by
  have hv := congrArg Fin.val h; have hne : u.val ≠ v.val := fun heq ↦ huv (Fin.ext heq)
  dsimp [skipTwo, skipTwoVal] at hv; split_ifs at hv <;> omega

private lemma skipTwo_symm {n : ℕ} (u v : Fin n) (huv : u ≠ v) (x : Fin (n - 2)) :
    skipTwo u v huv x = skipTwo v u huv.symm x := by
  ext; dsimp [skipTwo]; rw [Nat.min_comm, Nat.max_comm]

private lemma skipTwo_ne_right {n : ℕ} (u v : Fin n) (huv : u ≠ v) (x : Fin (n - 2)) :
    skipTwo u v huv x ≠ v := by
  rw [skipTwo_symm]; exact skipTwo_ne_left v u huv.symm x

private def rkVal {n : ℕ} (u v : Fin n) : ℕ :=
  if u < v then u.val else u.val - 1

private lemma rkVal_le {n : ℕ} (u v : Fin n) : rkVal u v ≤ n - 2 := by
  dsimp [rkVal]; split_ifs with hlt
  · have : u.val < v.val := hlt; have := v.isLt; omega
  · have := u.isLt; omega

private lemma skipTwo_lt_left {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin (n - 2)) :
    skipTwo u v huv x < u ↔ x.val < rkVal u v := by
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  rw [Fin.lt_def]; dsimp [skipTwo, skipTwoVal, rkVal]
  rcases le_total u.val v.val with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, ite_eq_left (Fin.lt_def.mpr (by omega) : u < v)]
    split_ifs <;> omega
  · rw [min_eq_right hle, max_eq_left hle, ite_eq_right (not_lt_of_ge hle : ¬ u < v)]
    split_ifs <;> omega

private lemma left_lt_skipTwo {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin (n - 2)) :
    u < skipTwo u v huv x ↔ rkVal u v ≤ x.val := by
  refine ⟨fun h ↦ not_lt.mp (mt (skipTwo_lt_left huv x).mpr (not_lt_of_gt h)), fun h ↦ ?_⟩
  rcases lt_trichotomy u (skipTwo u v huv x) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm (skipTwo_ne_left u v huv x)
  · exact absurd ((skipTwo_lt_left huv x).mp hgt) (not_lt_of_ge h)

private lemma skipTwo_lt_right {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin (n - 2)) :
    skipTwo u v huv x < v ↔ x.val < rkVal v u := by
  rw [skipTwo_symm]; exact skipTwo_lt_left huv.symm x
private lemma right_lt_skipTwo {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin (n - 2)) :
    v < skipTwo u v huv x ↔ rkVal v u ≤ x.val := by
  rw [skipTwo_symm]; exact left_lt_skipTwo huv.symm x

private noncomputable def cand {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v)
    (s : Fin (n - 2)) : Equiv.Perm (Fin n) :=
  let τ := posRot (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (s.val + 1)
  let f : Fin n → Fin n := fun i ↦
    if i.val = 0 then u else if i.val = 1 then v else skipTwo u v huv (τ ⟨i.val - 2, by omega⟩)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun i j hij ↦ by
    dsimp only [f] at hij; split_ifs at hij
    · exact Fin.ext (by omega)
    · exact absurd hij huv
    · exact absurd hij.symm (skipTwo_ne_left u v huv _)
    · exact absurd hij.symm huv
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (skipTwo_ne_right u v huv _)
    · exact absurd hij (skipTwo_ne_left u v huv _)
    · exact absurd hij (skipTwo_ne_right u v huv _)
    · have hv := congrArg Fin.val (τ.injective ((skipTwo_strictMono u v huv).injective hij))
      dsimp at hv; exact Fin.ext (by omega), rfl⟩)

private lemma cand_zero {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v) (s : Fin (n - 2)) :
    cand hn u v huv s ⟨0, by omega⟩ = u := by simp [cand]
private lemma cand_one {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v) (s : Fin (n - 2)) :
    cand hn u v huv s ⟨1, by omega⟩ = v := by simp [cand]

private lemma cand_of_ge_two {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v) (s : Fin (n - 2))
    {i : Fin n} (hi : 2 ≤ i.val) :
    cand hn u v huv s i = skipTwo u v huv
      (posRot (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (s.val + 1) ⟨i.val - 2, by omega⟩) := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [cand, h0, h1]

private lemma cand_add_two {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v) (s t : Fin (n - 2)) :
    cand hn u v huv s ⟨t.val + 2, by omega⟩ = skipTwo u v huv
      (posRot (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (s.val + 1) t) := by
  rw [cand_of_ge_two hn u v huv s (by dsimp; omega)]; congr 2

private abbrev ParamType (n : ℕ) : Type := { x : Fin n × Fin n // x.1 ≠ x.2 } × Fin (n - 2)
private noncomputable def candParam {n : ℕ} (hn : 3 ≤ n) (w : ParamType n) : Equiv.Perm (Fin n) :=
  cand hn w.1.1.1 w.1.1.2 w.1.2 w.2

private lemma candParam_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (candParam hn) := fun ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ h ↦ by
  have hu : p₁.1.1 = p₂.1.1 := by
    simpa only [candParam, cand_zero] using Equiv.Perm.ext_iff.mp h ⟨0, by omega⟩
  have hv : p₁.1.2 = p₂.1.2 := by
    simpa only [candParam, cand_one] using Equiv.Perm.ext_iff.mp h ⟨1, by omega⟩
  have hp : p₁ = p₂ := Subtype.ext (Prod.ext hu hv); subst hp
  have h2 : cand hn p₁.1.1 p₁.1.2 p₁.2 s₁ ⟨2, by omega⟩ =
      cand hn p₁.1.1 p₁.1.2 p₁.2 s₂ ⟨2, by omega⟩ := Equiv.Perm.ext_iff.mp h ⟨2, by omega⟩
  rw [cand_of_ge_two hn _ _ _ s₁ (by dsimp; omega),
    cand_of_ge_two hn _ _ _ s₂ (by dsimp; omega)] at h2
  have hrot := (skipTwo_strictMono p₁.1.1 p₁.1.2 p₁.2).injective h2
  rw [posRot_apply_of_lt _ (by have := s₁.isLt; dsimp; omega),
    posRot_apply_of_lt _ (by have := s₂.isLt; dsimp; omega)] at hrot
  have hs := congrArg Fin.val (Fin.revPerm.injective hrot)
  dsimp at hs; exact congrArg (Prod.mk p₁) (Fin.ext (by omega))

private lemma exists_candParam_of_suffix_avoids {n : ℕ} (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (h123 : ∀ a b c : Fin (n - 2), a < b → b < c →
      ¬ (p ⟨a.val + 2, by omega⟩ < p ⟨b.val + 2, by omega⟩ ∧
        p ⟨b.val + 2, by omega⟩ < p ⟨c.val + 2, by omega⟩))
    (h231 : ∀ a b c : Fin (n - 2), a < b → b < c →
      ¬ (p ⟨c.val + 2, by omega⟩ < p ⟨a.val + 2, by omega⟩ ∧
        p ⟨a.val + 2, by omega⟩ < p ⟨b.val + 2, by omega⟩))
    (h312 : ∀ a b c : Fin (n - 2), a < b → b < c →
      ¬ (p ⟨b.val + 2, by omega⟩ < p ⟨c.val + 2, by omega⟩ ∧
        p ⟨c.val + 2, by omega⟩ < p ⟨a.val + 2, by omega⟩)) :
    ∃ w : ParamType n, candParam hn w = p := by
  let u := p ⟨0, by omega⟩; let v := p ⟨1, by omega⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val (p.injective h); dsimp at this; omega
  have hne_uv : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hab : min u.val v.val < max u.val v.val := by
    rcases le_total u.val v.val with h | h
    · rw [min_eq_left h, max_eq_right h]; omega
    · rw [min_eq_right h, max_eq_left h]; omega
  have hbn : max u.val v.val < n := max_lt u.isLt v.isLt
  have hne_ab : ∀ t : Fin (n - 2), (p ⟨t.val + 2, by omega⟩).val ≠ min u.val v.val ∧
      (p ⟨t.val + 2, by omega⟩).val ≠ max u.val v.val := fun t ↦ by
    have hnu : (p ⟨t.val + 2, by omega⟩).val ≠ u.val := fun h ↦ by
      have := congrArg Fin.val (p.injective (Fin.ext h)); dsimp at this; omega
    have hnv : (p ⟨t.val + 2, by omega⟩).val ≠ v.val := fun h ↦ by
      have := congrArg Fin.val (p.injective (Fin.ext h)); dsimp at this; omega
    rcases le_total u.val v.val with h | h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨hnu, hnv⟩
    · rw [min_eq_right h, max_eq_left h]; exact ⟨hnv, hnu⟩
  let g : Fin (n - 2) → Fin (n - 2) := fun t ↦
    ⟨unskipTwoVal (min u.val v.val) (max u.val v.val) (p ⟨t.val + 2, by omega⟩).val, by
      have := (p ⟨t.val + 2, by omega⟩).isLt; have := (hne_ab t).1; have := (hne_ab t).2
      dsimp [unskipTwoVal]; split_ifs <;> omega⟩
  have hg_skip : ∀ t : Fin (n - 2), skipTwo u v huv (g t) = p ⟨t.val + 2, by omega⟩ := fun t ↦
    Fin.ext (by
      have := (hne_ab t).1; have := (hne_ab t).2
      dsimp [skipTwo, g, skipTwoVal, unskipTwoVal]; split_ifs <;> omega)
  have hg_inj : Function.Injective g := fun a b h ↦ by
    have hsk := congrArg (skipTwo u v huv) h; rw [hg_skip, hg_skip] at hsk
    have hv := congrArg Fin.val (p.injective hsk); dsimp at hv; exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin (n - 2)) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hτ_skip : ∀ t : Fin (n - 2), skipTwo u v huv (τ t) = p ⟨t.val + 2, by omega⟩ := hg_skip
  have hτ_lt : ∀ a b : Fin (n - 2), τ a < τ b ↔
      p ⟨a.val + 2, by omega⟩ < p ⟨b.val + 2, by omega⟩ := fun a b ↦ by
    rw [← hτ_skip a, ← hτ_skip b]; exact (skipTwo_strictMono u v huv).lt_iff_lt.symm
  have hτ_orb : τ ∈ circularOrbit (Fin.revPerm : Equiv.Perm (Fin (n - 2))) := by
    rw [← avoids_perm123_perm231_perm312_iff (by omega) τ,
      Equiv.Perm.avoidsPattern_perm123_iff, Equiv.Perm.avoidsPattern_perm231_iff,
      Equiv.Perm.avoidsPattern_perm312_iff]
    exact ⟨fun a b c hab' hbc' ⟨h1, h2⟩ ↦
        h123 a b c hab' hbc' ⟨(hτ_lt a b).mp h1, (hτ_lt b c).mp h2⟩,
      fun a b c hab' hbc' ⟨h1, h2⟩ ↦
        h231 a b c hab' hbc' ⟨(hτ_lt c a).mp h1, (hτ_lt a b).mp h2⟩,
      fun a b c hab' hbc' ⟨h1, h2⟩ ↦
        h312 a b c hab' hbc' ⟨(hτ_lt b c).mp h1, (hτ_lt c a).mp h2⟩⟩
  obtain ⟨k, hk1, hkm, hk_eq⟩ := mem_circularOrbit.mp hτ_orb
  refine ⟨⟨⟨(u, v), huv⟩, ⟨k - 1, by omega⟩⟩, Equiv.ext fun i ↦ ?_⟩
  by_cases hi0 : i.val = 0
  · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩)]; exact cand_zero hn u v huv _
  · by_cases hi1 : i.val = 1
    · rw [(Fin.ext hi1 : i = ⟨1, by omega⟩)]; exact cand_one hn u v huv _
    · dsimp [candParam]; rw [cand_of_ge_two hn u v huv _ (by omega)]; dsimp
      rw [show k - 1 + 1 = k by omega, hk_eq, hτ_skip ⟨i.val - 2, by omega⟩]
      exact congrArg p (Fin.ext (by dsimp; omega))

/-! #### Pair-order and rank lemmas on `posRot Fin.revPerm (s + 1)` -/

private lemma exists_lt_posRot_revPerm_of_lt {m : ℕ} (s : Fin m) {x y : Fin m} (hxy : x < y) :
    (∃ a b : Fin m, a < b ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a = x ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b = y) ↔
      x.val < m - s.val ∧ m - s.val ≤ y.val := by
  let τ := posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1)
  have hτ_lt : ∀ t : Fin m, t.val < m - s.val → (τ t).val = m - 1 - (t.val + s.val) :=
    fun t ht ↦ by
      dsimp [τ]; rw [posRot_apply_of_lt _ (by omega)]
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hτ_ge : ∀ t : Fin m, m - s.val ≤ t.val → (τ t).val = 2 * m - 1 - s.val - t.val :=
    fun t ht ↦ by
      dsimp [τ]; rw [posRot_apply_of_ge _ (by have := s.isLt; omega) (by omega)]
      simp only [Fin.revPerm_apply, Fin.val_rev]; have := t.isLt; have := s.isLt; omega
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have hv_lt : (τ a).val < (τ b).val := hxy
    have ha_lt_b : a.val < b.val := hab
    by_cases ha : a.val < m - s.val
    · by_cases hb : b.val < m - s.val
      · rw [hτ_lt a ha, hτ_lt b hb] at hv_lt; omega
      · rw [hτ_lt a ha, hτ_ge b (Nat.le_of_not_lt hb)]
        have := b.isLt; have := s.isLt; omega
    · have ha' : m - s.val ≤ a.val := Nat.le_of_not_lt ha
      have hb' : m - s.val ≤ b.val := ha'.trans (le_of_lt ha_lt_b)
      rw [hτ_ge a ha', hτ_ge b hb'] at hv_lt; have := b.isLt; have := s.isLt; omega
  · rintro ⟨hx, hy⟩
    let a : Fin m := ⟨m - 1 - s.val - x.val, by have := s.isLt; omega⟩
    let b : Fin m := ⟨2 * m - 1 - s.val - y.val, by have := y.isLt; have := s.isLt; omega⟩
    have ha : a.val < m - s.val := by dsimp [a]; have := s.isLt; omega
    have hb : m - s.val ≤ b.val := by dsimp [b]; have := y.isLt; omega
    exact ⟨a, b, Fin.lt_def.mpr (lt_of_lt_of_le ha hb),
      Fin.ext (by rw [hτ_lt a ha]; dsimp [a]; omega),
      Fin.ext (by rw [hτ_ge b hb]; dsimp [b]; have := y.isLt; omega)⟩

private lemma exists_gt_posRot_revPerm_of_lt {m : ℕ} (s : Fin m) {x y : Fin m} (hxy : x < y) :
    (∃ a b : Fin m, a < b ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a = y ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b = x) ↔
      y.val < m - s.val ∨ m - s.val ≤ x.val := by
  let τ := posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1)
  have h1 : (∃ a b : Fin m, a < b ∧ τ a = y ∧ τ b = x) ↔ τ.symm y < τ.symm x :=
    ⟨fun ⟨_, _, hab, hy', hx'⟩ ↦ by subst hy' hx'; simpa using hab,
     fun h ↦ ⟨τ.symm y, τ.symm x, h, τ.apply_symm_apply y, τ.apply_symm_apply x⟩⟩
  have h2 : (∃ a b : Fin m, a < b ∧ τ a = x ∧ τ b = y) ↔ τ.symm x < τ.symm y :=
    ⟨fun ⟨_, _, hab, hx', hy'⟩ ↦ by subst hx' hy'; simpa using hab,
     fun h ↦ ⟨τ.symm x, τ.symm y, h, τ.apply_symm_apply x, τ.apply_symm_apply y⟩⟩
  have hne : τ.symm x ≠ τ.symm y := fun h ↦ hxy.ne (τ.symm.injective h)
  have hlt_iff : τ.symm y < τ.symm x ↔ ¬ (τ.symm x < τ.symm y) := by
    rcases lt_trichotomy (τ.symm x) (τ.symm y) with h | h | h
    · exact ⟨fun h' ↦ absurd h' (not_lt_of_gt h), fun hn ↦ absurd h hn⟩
    · exact absurd h hne
    · exact ⟨fun _ ↦ not_lt_of_gt h, fun _ ↦ h⟩
  rw [h1, hlt_iff, ← h2, exists_lt_posRot_revPerm_of_lt s hxy]
  have : x.val < y.val := hxy; omega

private lemma exists_inc_above_iff {m : ℕ} (s : Fin m) {R : ℕ} (hR : R ≤ m) :
    (∃ a b : Fin m, a < b ∧
      R ≤ (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a).val ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a <
        posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b) ↔
      0 < s.val ∧ R < m - s.val := by
  constructor
  · rintro ⟨a, b, hab, hRa, hlt⟩
    obtain ⟨hx, hy⟩ := (exists_lt_posRot_revPerm_of_lt s hlt).mp ⟨a, b, hab, rfl, rfl⟩
    have := (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b).isLt; omega
  · rintro ⟨hs_pos, hR_lt⟩
    have hs_lt := s.isLt
    let x : Fin m := ⟨R, by omega⟩; let y : Fin m := ⟨m - s.val, by omega⟩
    have hxy : x < y := Fin.lt_def.mpr hR_lt
    obtain ⟨a, b, hab, ha, hb⟩ := (exists_lt_posRot_revPerm_of_lt s hxy).mpr ⟨hR_lt, le_rfl⟩
    exact ⟨a, b, hab, by rw [ha], by rw [ha, hb]; exact hxy⟩

private lemma exists_inc_below_iff {m : ℕ} (s : Fin m) {R : ℕ} (hR : R ≤ m) :
    (∃ a b : Fin m, a < b ∧
      posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a <
        posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b ∧
      (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b).val < R) ↔
      0 < s.val ∧ m - s.val < R := by
  constructor
  · rintro ⟨a, b, hab, hlt, hRb⟩
    obtain ⟨hx, hy⟩ := (exists_lt_posRot_revPerm_of_lt s hlt).mp ⟨a, b, hab, rfl, rfl⟩; omega
  · rintro ⟨hs_pos, hR_gt⟩
    have hs_lt := s.isLt
    let x : Fin m := ⟨0, by omega⟩; let y : Fin m := ⟨m - s.val, by omega⟩
    have hxy : x < y := Fin.lt_def.mpr (by dsimp [x, y]; omega)
    obtain ⟨a, b, hab, ha, hb⟩ :=
      (exists_lt_posRot_revPerm_of_lt s hxy).mpr ⟨by dsimp [x]; omega, le_rfl⟩
    exact ⟨a, b, hab, by rw [ha, hb]; exact hxy, by rw [hb]; exact hR_gt⟩

private lemma exists_dec_split_iff {m : ℕ} (s : Fin m) {R : ℕ} (hR : R ≤ m) :
    (∃ a b : Fin m, a < b ∧
      (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b).val < R ∧
      R ≤ (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a).val) ↔
      (0 < R ∧ R < m - s.val) ∨ (m - s.val < R ∧ R < m) := by
  constructor
  · rintro ⟨a, b, hab, hbR, hRa⟩
    have hlt : posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) b <
        posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a := Fin.lt_def.mpr (hbR.trans_le hRa)
    rcases (exists_gt_posRot_revPerm_of_lt s hlt).mp ⟨a, b, hab, rfl, rfl⟩ with hy | hx
    · exact Or.inl ⟨by omega, by omega⟩
    · have := (posRot (Fin.revPerm : Equiv.Perm (Fin m)) (s.val + 1) a).isLt
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hR0, hRlt⟩ | ⟨hRgt, hRm⟩)
    · have hs_lt := s.isLt
      let x : Fin m := ⟨0, by omega⟩; let y : Fin m := ⟨R, by omega⟩
      have hxy : x < y := Fin.lt_def.mpr hR0
      obtain ⟨a, b, hab, ha, hb⟩ := (exists_gt_posRot_revPerm_of_lt s hxy).mpr (Or.inl hRlt)
      exact ⟨a, b, hab, by rw [hb]; exact hR0, by rw [ha]⟩
    · let x : Fin m := ⟨m - s.val, by omega⟩; let y : Fin m := ⟨R, hRm⟩
      have hxy : x < y := Fin.lt_def.mpr hRgt
      obtain ⟨a, b, hab, ha, hb⟩ := (exists_gt_posRot_revPerm_of_lt s hxy).mpr (Or.inr le_rfl)
      exact ⟨a, b, hab, by rw [hb]; exact hRgt, by rw [ha]⟩

private lemma linear_rank_prop_iff {m sv A B : ℕ} (hsv : sv < m) (hA : A ≤ m) (hB : B ≤ m)
    {Q : Prop} :
    (¬ ((Q ∧ B < m) ∨ (0 < sv ∧ A < m - sv) ∨ (0 < sv ∧ B < m - sv)) ∧
      ¬ ((Q ∧ B < m) ∨ ((0 < B ∧ B < m - sv) ∨ (m - sv < B ∧ B < m)) ∨ (0 < sv ∧ A < m - sv)) ∧
      ¬ ((Q ∧ B < m) ∨ ((0 < A ∧ A < m - sv) ∨ (m - sv < A ∧ A < m)) ∨
        ((0 < B ∧ B < m - sv) ∨ (m - sv < B ∧ B < m)))) ↔
      (A = (m - sv) % m ∨ A = m) ∧ (B = (m - sv) % m ∨ B = m) ∧ ¬ (Q ∧ B < m) := by
  by_cases hQ : Q <;> simp only [hQ, true_and, false_and, false_or, not_false_eq_true, and_true]
  · by_cases hs0 : sv = 0
    · rw [hs0, Nat.sub_zero, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : m - sv < m)]; omega
  · by_cases hs0 : sv = 0
    · rw [hs0, Nat.sub_zero, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : m - sv < m)]; omega

private lemma mem_3chain_123_cand_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v)
    (s : Fin (n - 2)) :
    cand hn u v huv s ∈
      posRot3ChainFinset n PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312 ↔
      (rkVal u v = (n - 2 - s.val) % (n - 2) ∨ rkVal u v = n - 2) ∧
        (rkVal v u = (n - 2 - s.val) % (n - 2) ∨ rkVal v u = n - 2) ∧
        ¬ (u < v ∧ rkVal v u < n - 2) := by
  let τ := posRot (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (s.val + 1)
  have hA_le : rkVal u v ≤ n - 2 := rkVal_le u v
  have hB_le : rkVal v u ≤ n - 2 := rkVal_le v u
  have hex_B : (∃ t : Fin (n - 2), rkVal v u ≤ (τ t).val) ↔ rkVal v u < n - 2 :=
    ⟨fun ⟨t, ht⟩ ↦ ht.trans_lt (τ t).isLt, fun hlt ↦
      ⟨τ.symm ⟨n - 3, by omega⟩, by rw [τ.apply_symm_apply]; dsimp; omega⟩⟩
  have h_p123 : (cand hn u v huv s).ContainsPattern PatternPerm.perm123 ↔
      (u < v ∧ rkVal v u < n - 2) ∨ (0 < s.val ∧ rkVal u v < n - 2 - s.val) ∨
        (0 < s.val ∧ rkVal v u < n - 2 - s.val) := by
    rw [Equiv.Perm.containsPattern_perm123_iff,
      exists_triple_prefix2 hn _ (fun x y z ↦ x < y ∧ y < z)]
    simp only [cand_zero, cand_one, cand_add_two, left_lt_skipTwo huv, right_lt_skipTwo huv,
      (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [exists_and_left, hex_B, exists_inc_above_iff s hA_le, exists_inc_above_iff s hB_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm123_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm123 (n - 2) (s.val + 1)))))
  have h_p231 : (posRot (cand hn u v huv s) 2).ContainsPattern PatternPerm.perm231 ↔
      (u < v ∧ rkVal v u < n - 2) ∨ ((0 < rkVal v u ∧ rkVal v u < n - 2 - s.val) ∨
        (n - 2 - s.val < rkVal v u ∧ rkVal v u < n - 2)) ∨
        (0 < s.val ∧ rkVal u v < n - 2 - s.val) := by
    rw [Equiv.Perm.containsPattern_perm231_iff,
      exists_triple_posRot2 hn _ (fun x y z ↦ z < x ∧ x < y)]
    simp only [cand_zero, cand_one, cand_add_two, left_lt_skipTwo huv, right_lt_skipTwo huv,
      skipTwo_lt_right huv, (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [exists_and_left, hex_B, exists_dec_split_iff s hB_le, exists_inc_above_iff s hA_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm231_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm231 (n - 2) (s.val + 1)))))
  have h_p312 : (posRot (cand hn u v huv s) 3).ContainsPattern PatternPerm.perm312 ↔
      (u < v ∧ rkVal v u < n - 2) ∨ ((0 < rkVal u v ∧ rkVal u v < n - 2 - s.val) ∨
        (n - 2 - s.val < rkVal u v ∧ rkVal u v < n - 2)) ∨
        ((0 < rkVal v u ∧ rkVal v u < n - 2 - s.val) ∨
        (n - 2 - s.val < rkVal v u ∧ rkVal v u < n - 2)) := by
    rw [Equiv.Perm.containsPattern_perm312_iff,
      exists_triple_posRot3 hn _ (fun x y z ↦ y < z ∧ z < x)]
    simp only [cand_zero, cand_one, cand_add_two, left_lt_skipTwo huv, right_lt_skipTwo huv,
      skipTwo_lt_left huv, skipTwo_lt_right huv, (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [exists_and_left, hex_B, exists_dec_split_iff s hA_le, exists_dec_split_iff s hB_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm312_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm312 (n - 2) (s.val + 1)))))
  rw [mem_posRot3ChainFinset, Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.avoidsPattern_iff, h_p123, h_p231, h_p312]
  exact linear_rank_prop_iff s.isLt hA_le hB_le

private lemma mem_3chain_312_cand_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) (huv : u ≠ v)
    (s : Fin (n - 2)) :
    cand hn u v huv s ∈
      posRot3ChainFinset n PatternPerm.perm312 PatternPerm.perm123 PatternPerm.perm231 ↔
      ¬ (v < u ∧ rkVal v u < rkVal u v) ∧
        (s.val = 0 ∨ (rkVal u v = n - 2 - s.val ∧ rkVal v u = n - 2 - s.val)) := by
  let τ := posRot (Fin.revPerm : Equiv.Perm (Fin (n - 2))) (s.val + 1)
  have hA_le : rkVal u v ≤ n - 2 := rkVal_le u v
  have hB_le : rkVal v u ≤ n - 2 := rkVal_le v u
  have hex_mid : (∃ t : Fin (n - 2), rkVal v u ≤ (τ t).val ∧ (τ t).val < rkVal u v) ↔
      v < u ∧ rkVal v u < rkVal u v := by
    refine ⟨fun ⟨t, ht1, ht2⟩ ↦ ?_, fun ⟨hvu, hBA⟩ ↦
      ⟨τ.symm ⟨rkVal v u, by omega⟩, by rw [τ.apply_symm_apply],
        by rw [τ.apply_symm_apply]; exact hBA⟩⟩
    have hBA : rkVal v u < rkVal u v := ht1.trans_lt ht2
    refine ⟨?_, hBA⟩
    by_contra hnv
    have hlt : u < v := lt_of_le_of_ne (not_lt.mp hnv) huv
    dsimp [rkVal] at hBA
    rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)] at hBA
    have : u.val < v.val := hlt; omega
  have h_p312 : (cand hn u v huv s).ContainsPattern PatternPerm.perm312 ↔
      (v < u ∧ rkVal v u < rkVal u v) ∨ (0 < s.val ∧ n - 2 - s.val < rkVal u v) ∨
        (0 < s.val ∧ n - 2 - s.val < rkVal v u) := by
    rw [Equiv.Perm.containsPattern_perm312_iff,
      exists_triple_prefix2 hn _ (fun x y z ↦ y < z ∧ z < x)]
    simp only [cand_zero, cand_one, cand_add_two, right_lt_skipTwo huv, skipTwo_lt_left huv,
      skipTwo_lt_right huv, (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [hex_mid, exists_inc_below_iff s hA_le, exists_inc_below_iff s hB_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm312_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm312 (n - 2) (s.val + 1)))))
  have h_p123 : (posRot (cand hn u v huv s) 2).ContainsPattern PatternPerm.perm123 ↔
      (v < u ∧ rkVal v u < rkVal u v) ∨ (0 < s.val ∧ rkVal v u < n - 2 - s.val) ∨
        (0 < s.val ∧ n - 2 - s.val < rkVal u v) := by
    rw [Equiv.Perm.containsPattern_perm123_iff,
      exists_triple_posRot2 hn _ (fun x y z ↦ x < y ∧ y < z)]
    simp only [cand_zero, cand_one, cand_add_two, right_lt_skipTwo huv, skipTwo_lt_left huv,
      (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [hex_mid, exists_inc_above_iff s hB_le, exists_inc_below_iff s hA_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm123_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm123 (n - 2) (s.val + 1)))))
  have h_p231 : (posRot (cand hn u v huv s) 3).ContainsPattern PatternPerm.perm231 ↔
      (v < u ∧ rkVal v u < rkVal u v) ∨ (0 < s.val ∧ rkVal u v < n - 2 - s.val) ∨
        (0 < s.val ∧ rkVal v u < n - 2 - s.val) := by
    rw [Equiv.Perm.containsPattern_perm231_iff,
      exists_triple_posRot3 hn _ (fun x y z ↦ z < x ∧ x < y)]
    simp only [cand_zero, cand_one, cand_add_two, left_lt_skipTwo huv, right_lt_skipTwo huv,
      skipTwo_lt_left huv, (skipTwo_strictMono u v huv).lt_iff_lt]
    rw [hex_mid, exists_inc_above_iff s hA_le, exists_inc_above_iff s hB_le]
    exact or_congr_right (or_congr_right (or_iff_left
      (mt (Equiv.Perm.containsPattern_perm231_iff τ).mpr
        (posRot_revPerm_avoidsPattern_perm231 (n - 2) (s.val + 1)))))
  rw [mem_posRot3ChainFinset, Equiv.Perm.avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff,
    Equiv.Perm.avoidsPattern_iff, h_p312, h_p123, h_p231]
  omega

private def mkPair {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    { x : Fin n × Fin n // x.1 ≠ x.2 } :=
  ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun h ↦ hab (congrArg Fin.val h)⟩

private lemma card_biUnion_candParam {n : ℕ} (hn : 3 ≤ n)
    (F : Fin (n - 2) → Finset { x : Fin n × Fin n // x.1 ≠ x.2 }) :
    (((Finset.univ : Finset (Fin (n - 2))).biUnion fun s ↦
      (F s).map ⟨fun x ↦ (x, s), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩).image
        (candParam hn)).card = ∑ s : Fin (n - 2), (F s).card := by
  have hdisj : (((Finset.univ : Finset (Fin (n - 2))) : Set (Fin (n - 2)))).PairwiseDisjoint
      (fun s ↦ (F s).map ⟨fun x ↦ (x, s), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
      rcases Finset.mem_map.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hw₂ with ⟨_, _, heq⟩
      exact hne (Prod.ext_iff.mp heq).2.symm
  rw [Finset.card_image_of_injective _ (candParam_injective hn), Finset.card_biUnion hdisj]
  simp only [Finset.card_map]

end SuffixParametrization

/-! ### 4. Linear enumeration of rotational 3-chains with non-monotone `q^{(2)}` -/

section LinearThreeChain

private def linearSliceFinset {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2)) :
    Finset { x : Fin n × Fin n // x.1 ≠ x.2 } :=
  let c := (n - 2 - s.val) % (n - 2)
  have hc_lt : c < n - 2 := Nat.mod_lt _ (by omega)
  { mkPair (n - 1) (n - 2) (by omega) (by omega) (by omega),
    mkPair (n - 2) (n - 1) (by omega) (by omega) (by omega),
    mkPair (n - 1) c (by omega) (by omega) (by omega),
    mkPair c (n - 1) (by omega) (by omega) (by omega),
    mkPair (c + 1) c (by omega) (by omega) (by omega) }

private lemma card_linearSliceFinset {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2)) :
    (linearSliceFinset hn s).card = 5 := by
  have hc_lt : (n - 2 - s.val) % (n - 2) < n - 2 := Nat.mod_lt _ (by omega)
  have hval : ∀ {a b : { x : Fin n × Fin n // x.1 ≠ x.2 }},
      ((a.1.1.val = b.1.1.val ∧ a.1.2.val = b.1.2.val) → False) → a ≠ b :=
    fun h heq ↦ h ⟨congrArg (fun z ↦ z.1.1.val) heq, congrArg (fun z ↦ z.1.2.val) heq⟩
  dsimp only [linearSliceFinset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact hval (by dsimp [mkPair]; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hval (by dsimp [mkPair]; omega), hval (by dsimp [mkPair]; omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hval (by dsimp [mkPair]; omega), hval (by dsimp [mkPair]; omega),
      hval (by dsimp [mkPair]; omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hval (by dsimp [mkPair]; omega), hval (by dsimp [mkPair]; omega),
      hval (by dsimp [mkPair]; omega), hval (by dsimp [mkPair]; omega)⟩

private lemma mem_linearSliceFinset_iff {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2))
    (x : { x : Fin n × Fin n // x.1 ≠ x.2 }) :
    x ∈ linearSliceFinset hn s ↔
      (rkVal x.1.1 x.1.2 = (n - 2 - s.val) % (n - 2) ∨ rkVal x.1.1 x.1.2 = n - 2) ∧
        (rkVal x.1.2 x.1.1 = (n - 2 - s.val) % (n - 2) ∨ rkVal x.1.2 x.1.1 = n - 2) ∧
        ¬ (x.1.1 < x.1.2 ∧ rkVal x.1.2 x.1.1 < n - 2) := by
  rcases x with ⟨⟨u, v⟩, huv⟩
  have hc_lt : (n - 2 - s.val) % (n - 2) < n - 2 := Nat.mod_lt _ (by omega)
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hu_lt := u.isLt; have hv_lt := v.isLt
  have heq_iff : ∀ a b ha hb hab,
      (⟨(u, v), huv⟩ : { x : Fin n × Fin n // x.1 ≠ x.2 }) = mkPair a b ha hb hab ↔
        u.val = a ∧ v.val = b :=
    fun _ _ _ _ _ ↦ ⟨fun h ↦ ⟨congrArg (fun z ↦ z.1.1.val) h, congrArg (fun z ↦ z.1.2.val) h⟩,
      fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))⟩
  dsimp only [linearSliceFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, heq_iff, rkVal, Fin.lt_def]
  split_ifs <;> omega

/-- For `3 ≤ n`, `|S_n^{(3)}(123 : 231 : 312)| = 5n - 10`. -/
theorem card_posRot3ChainFinset_123_231_312 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312).card =
      5 * n - 10 := by
  have h_eq :
      posRot3ChainFinset n PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312 =
        ((Finset.univ : Finset (Fin (n - 2))).biUnion fun s ↦
          (linearSliceFinset hn s).map ⟨fun x ↦ (x, s),
            fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩).image (candParam hn) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hp
      obtain ⟨h123, h231, h312⟩ := mem_posRot3ChainFinset.mp hp
      obtain ⟨⟨x, s⟩, rfl⟩ := exists_candParam_of_suffix_avoids hn p
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h123
          ((Equiv.Perm.containsPattern_perm123_iff p).mpr ((exists_triple_prefix2 hn p
            (fun x y z ↦ x < y ∧ y < z)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h231
          ((Equiv.Perm.containsPattern_perm231_iff _).mpr ((exists_triple_posRot2 hn p
            (fun x y z ↦ z < x ∧ x < y)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h312
          ((Equiv.Perm.containsPattern_perm312_iff _).mpr ((exists_triple_posRot3 hn p
            (fun x y z ↦ y < z ∧ z < x)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
      exact ⟨(x, s), ⟨s, x, (mem_linearSliceFinset_iff hn s x).mpr
        ((mem_3chain_123_cand_iff hn x.1.1 x.1.2 x.2 s).mp hp), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, x, hx, rfl⟩, rfl⟩
      exact (mem_3chain_123_cand_iff hn x.1.1 x.1.2 x.2 s).mpr
        ((mem_linearSliceFinset_iff hn s x).mp hx)
  rw [h_eq, card_biUnion_candParam hn]
  simp only [card_linearSliceFinset hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]; omega

/-- For `3 ≤ n`, `|S_n^{(3)}(321 : 213 : 132)| = 5n - 10`. -/
theorem card_posRot3ChainFinset_321_213_132 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm321 PatternPerm.perm213 PatternPerm.perm132).card =
      5 * n - 10 := by
  simpa using (card_posRot3ChainFinset_complement n
    PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312).trans
    (card_posRot3ChainFinset_123_231_312 hn)

/-- For `3 ≤ n`, `|S_n^{(3)}(213 : 132 : 321)| = 5n - 10`. -/
theorem card_posRot3ChainFinset_213_132_321 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm213 PatternPerm.perm132 PatternPerm.perm321).card =
      5 * n - 10 := by
  simpa using (card_posRot3ChainFinset_reverse n
    PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312).trans
    (card_posRot3ChainFinset_123_231_312 hn)

/-- For `3 ≤ n`, `|S_n^{(3)}(231 : 312 : 123)| = 5n - 10`. -/
theorem card_posRot3ChainFinset_231_312_123 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm231 PatternPerm.perm312 PatternPerm.perm123).card =
      5 * n - 10 := by
  simpa using (card_posRot3ChainFinset_complement n
    PatternPerm.perm213 PatternPerm.perm132 PatternPerm.perm321).trans
    (card_posRot3ChainFinset_213_132_321 hn)

/-- For `3 ≤ n` and `q ∈ {123, 321, 213, 231}` (the length-3 patterns whose second positive
rotation is non-monotone), `|S_n^{(3)}(q : q^{(2)} : q^{(3)})| = 5n - 10`. -/
theorem card_posRotSelfChainFinset_linear {n : ℕ} (hn : 3 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm123, PatternPerm.perm321, PatternPerm.perm213,
      PatternPerm.perm231} : Finset PatternPerm)) :
    (posRotSelfChainFinset n q).card = 5 * n - 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm123] using
      card_posRot3ChainFinset_123_231_312 hn
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm321] using
      card_posRot3ChainFinset_321_213_132 hn
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm213] using
      card_posRot3ChainFinset_213_132_321 hn
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm231] using
      card_posRot3ChainFinset_231_312_123 hn

end LinearThreeChain

/-! ### 5. Quadratic enumeration of rotational 3-chains and Wilf-equivalence dichotomy -/

section QuadraticThreeChain

private lemma two_mul_card_lt_pairs {n : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 < x.2).card = n * (n - 1) := by
  let L := Finset.univ.filter fun x : Fin n × Fin n ↦ x.1 < x.2
  let R := Finset.univ.filter fun x : Fin n × Fin n ↦ x.2 < x.1
  have hLR : L.card = R.card := Finset.card_bij (fun x _ ↦ (x.2, x.1))
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun y hy ↦ ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
      rfl⟩)
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hxL hxR ↦
    lt_asymm (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  have hunion : L ∪ R = (Finset.univ : Finset (Fin n)).offDiag := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
      true_and, L, R]
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · exact ⟨fun _ ↦ ne_of_lt h, fun _ ↦ Or.inl h⟩
    · exact ⟨fun h' ↦ h'.elim (fun a ↦ absurd h (ne_of_lt a)) (fun a ↦ absurd h (ne_of_gt a)),
        fun hne ↦ absurd h hne⟩
    · exact ⟨fun _ ↦ ne_of_gt h, fun _ ↦ Or.inr h⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hLR, Finset.offDiag_card, Finset.card_univ,
    Fintype.card_fin] at hcard
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change 2 * L.card = (m + 1) * (m + 1 - 1); rw [Nat.add_sub_cancel]
  have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by rw [Nat.mul_succ, Nat.add_sub_cancel]
  omega

private def quadZeroSlice (n : ℕ) : Finset { x : Fin n × Fin n // x.1 ≠ x.2 } :=
  Finset.univ.filter fun x ↦ x.1.1 < x.1.2 ∨ x.1.1.val = x.1.2.val + 1

private lemma two_mul_card_quadZeroSlice {n : ℕ} (hn : 3 ≤ n) :
    2 * (quadZeroSlice n).card = n * (n - 1) + 2 * (n - 1) := by
  let A := (quadZeroSlice n).filter fun x ↦ x.1.1 < x.1.2
  let B := (quadZeroSlice n).filter fun x ↦ x.1.1.val = x.1.2.val + 1
  have hunion : quadZeroSlice n = A ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, quadZeroSlice, A, B]; tauto
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    have : x.1.1.val < x.1.2.val := (Finset.mem_filter.mp hxA).2
    have := (Finset.mem_filter.mp hxB).2; omega
  have hA : A.card = (Finset.univ.filter fun y : Fin n × Fin n ↦ y.1 < y.2).card :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, ne_of_lt (Finset.mem_filter.mp hy).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl
          (Finset.mem_filter.mp hy).2⟩, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
  have hB : B.card = n - 1 := by
    symm; rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
    refine Finset.card_bij
      (fun (t : Fin (n - 1)) _ ↦ mkPair (t.val + 1) t.val (by omega) (by omega) (by omega))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, rfl⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun z ↦ z.1.2.val) h)) fun x hx ↦ ?_
    have hval := (Finset.mem_filter.mp hx).2
    exact ⟨⟨x.1.2.val, by have := x.1.1.isLt; omega⟩, Finset.mem_univ _,
      Subtype.ext (Prod.ext (Fin.ext hval.symm) (Fin.ext rfl))⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.mul_add, hA,
    two_mul_card_lt_pairs (by omega), hB]

private def quadPosSlice {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2)) (hs : 0 < s.val) :
    Finset { x : Fin n × Fin n // x.1 ≠ x.2 } :=
  let c := n - 2 - s.val; have hc_lt : c < n - 2 := by have := s.isLt; omega
  { mkPair (c + 1) c (by omega) (by omega) (by omega),
    mkPair c (c + 1) (by omega) (by omega) (by omega) }

private lemma card_quadPosSlice {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2)) (hs : 0 < s.val) :
    (quadPosSlice hn s hs).card = 2 := by
  dsimp only [quadPosSlice]
  rw [Finset.card_insert_of_notMem, Finset.card_singleton]; rw [Finset.mem_singleton]
  intro h; have := congrArg (fun z ↦ z.1.1.val) h; dsimp [mkPair] at this; omega

private def quadSlice {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2)) :
    Finset { x : Fin n × Fin n // x.1 ≠ x.2 } :=
  if hs : 0 < s.val then quadPosSlice hn s hs else quadZeroSlice n

private lemma mem_quadSlice_iff {n : ℕ} (hn : 3 ≤ n) (s : Fin (n - 2))
    (x : { x : Fin n × Fin n // x.1 ≠ x.2 }) :
    x ∈ quadSlice hn s ↔
      ¬ (x.1.2 < x.1.1 ∧ rkVal x.1.2 x.1.1 < rkVal x.1.1 x.1.2) ∧
        (s.val = 0 ∨ (rkVal x.1.1 x.1.2 = n - 2 - s.val ∧ rkVal x.1.2 x.1.1 = n - 2 - s.val)) := by
  rcases x with ⟨⟨u, v⟩, huv⟩
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  have hu_lt := u.isLt; have hv_lt := v.isLt; dsimp only [quadSlice]
  by_cases hs : 0 < s.val
  · rw [dite_eq_left hs]; have hs_lt := s.isLt
    have heq_iff : ∀ a b ha hb hab,
        (⟨(u, v), huv⟩ : { x : Fin n × Fin n // x.1 ≠ x.2 }) = mkPair a b ha hb hab ↔
          u.val = a ∧ v.val = b :=
      fun _ _ _ _ _ ↦ ⟨fun h ↦ ⟨congrArg (fun z ↦ z.1.1.val) h, congrArg (fun z ↦ z.1.2.val) h⟩,
        fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))⟩
    dsimp only [quadPosSlice]
    simp only [Finset.mem_insert, Finset.mem_singleton, heq_iff, rkVal, Fin.lt_def]
    split_ifs <;> omega
  · rw [dite_eq_right hs]; dsimp only [quadZeroSlice]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rkVal, Fin.lt_def]
    split_ifs <;> omega

/-- Doubled cardinality formula `2 |S_n^{(3)}(312 : 123 : 231)| = (n + 7)(n - 2)` for `3 ≤ n`. -/
theorem two_mul_card_posRot3ChainFinset_312_123_231 {n : ℕ} (hn : 3 ≤ n) :
    2 * (posRot3ChainFinset n PatternPerm.perm312 PatternPerm.perm123 PatternPerm.perm231).card =
      (n + 7) * (n - 2) := by
  have h_eq :
      posRot3ChainFinset n PatternPerm.perm312 PatternPerm.perm123 PatternPerm.perm231 =
        ((Finset.univ : Finset (Fin (n - 2))).biUnion fun s ↦
          (quadSlice hn s).map ⟨fun x ↦ (x, s),
            fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩).image (candParam hn) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hp
      obtain ⟨h312, h123, h231⟩ := mem_posRot3ChainFinset.mp hp
      obtain ⟨⟨x, s⟩, rfl⟩ := exists_candParam_of_suffix_avoids hn p
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h123
          ((Equiv.Perm.containsPattern_perm123_iff _).mpr ((exists_triple_posRot2 hn p
            (fun x y z ↦ x < y ∧ y < z)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h231
          ((Equiv.Perm.containsPattern_perm231_iff _).mpr ((exists_triple_posRot3 hn p
            (fun x y z ↦ z < x ∧ x < y)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
        (fun a b c hab hbc h ↦ (Equiv.Perm.avoidsPattern_iff _ _).mp h312
          ((Equiv.Perm.containsPattern_perm312_iff p).mpr ((exists_triple_prefix2 hn p
            (fun x y z ↦ y < z ∧ z < x)).mpr (Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hbc, h⟩))))))
      exact ⟨(x, s), ⟨s, x, (mem_quadSlice_iff hn s x).mpr
        ((mem_3chain_312_cand_iff hn x.1.1 x.1.2 x.2 s).mp hp), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, x, hx, rfl⟩, rfl⟩
      exact (mem_3chain_312_cand_iff hn x.1.1 x.1.2 x.2 s).mpr
        ((mem_quadSlice_iff hn s x).mp hx)
  rw [h_eq, card_biUnion_candParam hn]
  let s₀ : Fin (n - 2) := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have hs₀ : (quadSlice hn s₀).card = (quadZeroSlice n).card := rfl
  have hrest : ∀ s ∈ (Finset.univ : Finset (Fin (n - 2))).erase s₀,
      (quadSlice hn s).card = 2 := fun s hs_mem ↦ by
    have hs_pos : 0 < s.val := by
      have : s.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hs_mem).1 (Fin.ext h); omega
    dsimp [quadSlice]; rw [dite_eq_left hs_pos]; exact card_quadPosSlice hn s hs_pos
  rw [hs₀, Finset.sum_congr rfl hrest, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.mul_add, two_mul_card_quadZeroSlice hn]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  rw [show d + 3 - 1 = d + 2 by omega, show d + 3 - 2 = d + 1 by omega,
    show d + 1 - 1 = d by omega]; ring

/-- For `3 ≤ n`, `|S_n^{(3)}(312 : 123 : 231)| = (n + 7)(n - 2) / 2`. -/
theorem card_posRot3ChainFinset_312_123_231 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm312 PatternPerm.perm123 PatternPerm.perm231).card =
      (n + 7) * (n - 2) / 2 := by
  rw [← two_mul_card_posRot3ChainFinset_312_123_231 hn, Nat.mul_div_right _ (by decide)]

/-- Doubled cardinality formula `2 |S_n^{(3)}(132 : 321 : 213)| = (n + 7)(n - 2)` for `3 ≤ n`. -/
theorem two_mul_card_posRot3ChainFinset_132_321_213 {n : ℕ} (hn : 3 ≤ n) :
    2 * (posRot3ChainFinset n PatternPerm.perm132 PatternPerm.perm321 PatternPerm.perm213).card =
      (n + 7) * (n - 2) := by
  rw [show posRot3ChainFinset n PatternPerm.perm132 PatternPerm.perm321 PatternPerm.perm213 =
    posRot3ChainFinset n PatternPerm.perm312.complement PatternPerm.perm123.complement
      PatternPerm.perm231.complement by simp,
    card_posRot3ChainFinset_complement]
  exact two_mul_card_posRot3ChainFinset_312_123_231 hn

/-- For `3 ≤ n`, `|S_n^{(3)}(132 : 321 : 213)| = (n + 7)(n - 2) / 2`. -/
theorem card_posRot3ChainFinset_132_321_213 {n : ℕ} (hn : 3 ≤ n) :
    (posRot3ChainFinset n PatternPerm.perm132 PatternPerm.perm321 PatternPerm.perm213).card =
      (n + 7) * (n - 2) / 2 := by
  rw [← two_mul_card_posRot3ChainFinset_132_321_213 hn, Nat.mul_div_right _ (by decide)]

/-- For `3 ≤ n` and `q ∈ {312, 132}` (the length-3 patterns whose second positive rotation is
monotone), `2 |S_n^{(3)}(q : q^{(2)} : q^{(3)})| = (n + 7)(n - 2)`. -/
theorem two_mul_card_posRotSelfChainFinset_quadratic {n : ℕ} (hn : 3 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm312, PatternPerm.perm132} : Finset PatternPerm)) :
    2 * (posRotSelfChainFinset n q).card = (n + 7) * (n - 2) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm312] using
      two_mul_card_posRot3ChainFinset_312_123_231 hn
  · simpa [posRotSelfChainFinset_of_size_three n PatternPerm.size_perm132] using
      two_mul_card_posRot3ChainFinset_132_321_213 hn

/-- For `3 ≤ n` and `q ∈ {312, 132}`, `|S_n^{(3)}(q : q^{(2)} : q^{(3)})| = (n + 7)(n - 2) / 2`. -/
theorem card_posRotSelfChainFinset_quadratic {n : ℕ} (hn : 3 ≤ n) {q : PatternPerm}
    (hq : q ∈ ({PatternPerm.perm312, PatternPerm.perm132} : Finset PatternPerm)) :
    (posRotSelfChainFinset n q).card = (n + 7) * (n - 2) / 2 := by
  rw [← two_mul_card_posRotSelfChainFinset_quadratic hn hq, Nat.mul_div_right _ (by decide)]

/-- Two patterns `q₁, q₂` of length `3` yield Wilf-equivalent self-rotational 3-chains
`S_n^{(3)}(q : q^{(2)} : q^{(3)})` over all `n ≥ 3` if and only if both belong to `{312, 132}` or
neither does. -/
theorem posRotSelfChain_wilfEquiv_iff_of_size_three {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) :
    (∀ n, 3 ≤ n → (posRotSelfChainFinset n q₁).card = (posRotSelfChainFinset n q₂).card) ↔
      ((q₁ = PatternPerm.perm312 ∨ q₁ = PatternPerm.perm132) ↔
        (q₂ = PatternPerm.perm312 ∨ q₂ = PatternPerm.perm132)) := by
  have hclass : ∀ {q : PatternPerm}, q.size = 3 →
      (q = PatternPerm.perm312 ∨ q = PatternPerm.perm132) ∨
        q ∈ ({PatternPerm.perm123, PatternPerm.perm321, PatternPerm.perm213,
          PatternPerm.perm231} : Finset PatternPerm) := fun {q} hq ↦ by
    rcases PatternPerm.eq_of_size_eq_three hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by simp) | exact Or.inr (by simp)
  have hnot : ∀ {q : PatternPerm},
      q ∈ ({PatternPerm.perm123, PatternPerm.perm321, PatternPerm.perm213,
        PatternPerm.perm231} : Finset PatternPerm) →
        ¬ (q = PatternPerm.perm312 ∨ q = PatternPerm.perm132) := fun h ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro hall; have h4 := hall 4 (by decide)
    rcases hclass hq₁ with h1 | h1 <;> rcases hclass hq₂ with h2 | h2
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · rw [card_posRotSelfChainFinset_quadratic (by decide) (by simpa using h1),
        card_posRotSelfChainFinset_linear (by decide) h2] at h4; omega
    · rw [card_posRotSelfChainFinset_linear (by decide) h1,
        card_posRotSelfChainFinset_quadratic (by decide) (by simpa using h2)] at h4; omega
    · exact ⟨fun h ↦ absurd h (hnot h1), fun h ↦ absurd h (hnot h2)⟩
  · intro hequiv n hn
    rcases hclass hq₁ with h1 | h1
    · rw [card_posRotSelfChainFinset_quadratic hn (by simpa using h1),
        card_posRotSelfChainFinset_quadratic hn (by simpa using hequiv.mp h1)]
    · rcases hclass hq₂ with h2 | h2
      · exact absurd (hequiv.mpr h2) (hnot h1)
      · rw [card_posRotSelfChainFinset_linear hn h1, card_posRotSelfChainFinset_linear hn h2]

/-- Self-rotational 3-chain Wilf-equivalence (`q ∈ S_3`, `n ≥ 3`) is determined by complements and
reverses (`{q₁, q₁^c, (q₁^{(3)})^r, (q₁^{(3)})^{rc}}`). -/
theorem posRotSelfChain_wilfEquiv_iff_compRev_of_size_three {q₁ q₂ : PatternPerm}
    (hq₁ : q₁.size = 3) (hq₂ : q₂.size = 3) :
    (∀ n, 3 ≤ n → (posRotSelfChainFinset n q₁).card = (posRotSelfChainFinset n q₂).card) ↔
      (q₂ = q₁ ∨ q₂ = q₁.complement ∨ q₂ = (patternPosRot q₁ 3).reverse ∨
        q₂ = (patternPosRot q₁ 3).revComplement) := by
  rw [posRotSelfChain_wilfEquiv_iff_of_size_three hq₁ hq₂]
  rcases PatternPerm.eq_of_size_eq_three hq₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases PatternPerm.eq_of_size_eq_three hq₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At `n = 3`, `S_3^{(3)}(123 : 231 : 312) = S_3 \ {123}`. -/
theorem posRot3ChainFinset_three_perm123 :
    posRot3ChainFinset 3 PatternPerm.perm123 PatternPerm.perm231 PatternPerm.perm312 =
      Finset.univ.erase (PatternPerm.perm123.perm : Equiv.Perm (Fin 3)) := by
  let e : Equiv.Perm (Fin 3) := PatternPerm.perm123.perm; change _ = Finset.univ.erase e
  refine Finset.eq_of_subset_of_card_le (fun p hp ↦ Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
    Finset.mem_univ p⟩) (by rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, card_posRot3ChainFinset_123_231_312 le_rfl]; decide)
  subst heq; exact ((Equiv.Perm.avoidsPattern_iff _ _).mp (mem_posRot3ChainFinset.mp hp).1)
    ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ _).mpr
      ⟨OrderEmbedding.ofStrictMono id fun _ _ h ↦ h, IsOrderIsomorphic.refl _⟩)

/-- At `n = 3`, `S_3^{(3)}(312 : 123 : 231) = S_3 \ {312}`. -/
theorem posRot3ChainFinset_three_perm312 :
    posRot3ChainFinset 3 PatternPerm.perm312 PatternPerm.perm123 PatternPerm.perm231 =
      Finset.univ.erase (PatternPerm.perm312.perm : Equiv.Perm (Fin 3)) := by
  let e : Equiv.Perm (Fin 3) := PatternPerm.perm312.perm; change _ = Finset.univ.erase e
  refine Finset.eq_of_subset_of_card_le (fun p hp ↦ Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
    Finset.mem_univ p⟩) (by rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, card_posRot3ChainFinset_312_123_231 le_rfl]; decide)
  subst heq; exact ((Equiv.Perm.avoidsPattern_iff _ _).mp (mem_posRot3ChainFinset.mp hp).1)
    ((Equiv.Perm.containsPattern_iff_exists_orderEmbedding _ _).mpr
      ⟨OrderEmbedding.ofStrictMono id fun _ _ h ↦ h, IsOrderIsomorphic.refl _⟩)

/-- At `n = 4`, the linear and quadratic length-3 self-chains have cards `10` and `11`. -/
theorem card_posRotSelfChainFinset_four_linear_and_quadratic :
    (posRotSelfChainFinset 4 PatternPerm.perm123).card = 10 ∧
      (posRotSelfChainFinset 4 PatternPerm.perm312).card = 11 :=
  ⟨card_posRotSelfChainFinset_linear (by decide) (by simp),
   card_posRotSelfChainFinset_quadratic (by decide) (by simp)⟩
end QuadraticThreeChain
end Papers.arxiv_2607_20750
end
