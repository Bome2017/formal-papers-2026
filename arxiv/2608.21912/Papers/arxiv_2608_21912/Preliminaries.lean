module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikuya Hamai, Yuto Nakashima, Shunsuke
   Inenaga, "The Parameterized Periodicity Lemma", arXiv:2608.21912,
   https://arxiv.org/abs/2608.21912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21912.Defs

import Mathlib.GroupTheory.Perm.Sign

/-!
# Preliminary Lemmas for Parameterized Periodicity

This module proves the cited preliminary lemmas of Section 2.4 of
Rikuya Hamai, Yuto Nakashima, and Shunsuke Inenaga,
*The Parameterized Periodicity Lemma* (`arXiv:2608.21912`), unconditionally under standard Lean
axioms.

## Main results

* `Papers.arxiv_2608_21912.lemma_prev_p_perlem1`: Lemma 2 (`lem:prev-p-perlem1`, Lemma 3 of
  Apostolico and Giancarlo 2008): if `p ∥_f s`, `q ∥_g s`, `p + q ≤ |s|`, and `f ∘ g = g ∘ f`,
  then `gcd p q ∥ s`.
* `Papers.arxiv_2608_21912.lemma_permutation`: Lemma 3 (`lem:permutation`, Lemma 5 of Hamai et
  al. 2024): if `2 ≤ |Σ|` and permutations `f`, `g` of `Σ` satisfy `(f ∘ g) a = (g ∘ f) a` on a
  subset `Σ' ⊆ Σ` of size `|Σ| - 2`, then `f ∘ g = g ∘ f`.
* `Papers.arxiv_2608_21912.lemma_substr_character_occ`: Lemma 6 (`lem:substr-character-occ`,
  Lemma 4 of Hamai et al. 2024): if `p ∥ s` and `s'` is a substring of `s` of length at least
  `p * (k - 1) + 1` with `1 ≤ k ≤ |Σ_s|`, then `k ≤ |Σ_{s'}|`.
-/

public section

namespace Papers.arxiv_2608_21912

section CommutingPeriods

variable {α : Type*}

private theorem lemma_prev_p_perlem1_aux {s : List α} :
    ∀ (n p q : ℕ) (f g : Equiv.Perm α),
      p + q = n →
      IsParamPeriodWith s f p →
      IsParamPeriodWith s g q →
      p + q ≤ s.length →
      f * g = g * f →
      IsParamPeriod s (Nat.gcd p q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p q f g hsum hp hq hlen hcomm
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hfg_l : f⁻¹ * g * f = g := by
        rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
      have hfg_inv : f⁻¹ * g = g * f⁻¹ := by
        calc
          f⁻¹ * g = (f⁻¹ * g * f) * f⁻¹ := (mul_inv_cancel_right (f⁻¹ * g) f).symm
          _ = g * f⁻¹ := by rw [hfg_l]
      have hcomm' : f * (f⁻¹ * g) = (f⁻¹ * g) * f := by
        rw [mul_inv_cancel_left, hfg_l]
      have hq' : IsParamPeriodWith s (f⁻¹ * g) (q - p) := by
        rw [isParamPeriodWith_iff_getElem]
        refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
        by_cases hip : i < p
        · have hiq : i + q < s.length := by omega
          have hg_i : g (s[i]'(by omega)) = s[i + q]'hiq :=
            fact_paramPeriod_getElem hq (by omega)
          have hf_step : f (s[i + (q - p)]'(by omega)) = s[i + q]'hiq := by
            have hidx : i + (q - p) + p = i + q := by omega
            simpa [hidx] using fact_paramPeriod_getElem hp (i := i + (q - p)) (by omega)
          rw [Equiv.Perm.mul_apply, hg_i, ← hf_step]
          simp
        · have hf_step : f (s[i - p]'(by omega)) = s[i]'(by omega) := by
            have hidx : i - p + p = i := by omega
            simpa [hidx] using fact_paramPeriod_getElem hp (i := i - p) (by omega)
          have hf_inv : f⁻¹ (s[i]'(by omega)) = s[i - p]'(by omega) := by
            rw [← hf_step]
            simp
          have hg_step : g (s[i - p]'(by omega)) = s[i + (q - p)]'hi := by
            have hidx : i - p + q = i + (q - p) := by omega
            simpa [hidx] using fact_paramPeriod_getElem hq (i := i - p) (by omega)
          rw [hfg_inv, Equiv.Perm.mul_apply, hf_inv, hg_step]
      have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := by
        rw [Nat.gcd_comm p (q - p), Nat.gcd_sub_self_left (Nat.le_of_lt hpq), Nat.gcd_comm]
      rw [← hgcd]
      exact ih (p + (q - p)) (by have := hp.pos; omega) p (q - p) f (f⁻¹ * g) rfl hp hq'
        (by omega) hcomm'
    · rw [Nat.gcd_self]
      exact hp.isParamPeriod
    · rw [Nat.gcd_comm]
      have hcomm_sym : g * f = f * g := hcomm.symm
      have hgp_l : g⁻¹ * f * g = f := by
        rw [mul_assoc, ← hcomm_sym, ← mul_assoc, inv_mul_cancel, one_mul]
      have hgp_inv : g⁻¹ * f = f * g⁻¹ := by
        calc
          g⁻¹ * f = (g⁻¹ * f * g) * g⁻¹ := (mul_inv_cancel_right (g⁻¹ * f) g).symm
          _ = f * g⁻¹ := by rw [hgp_l]
      have hcomm' : g * (g⁻¹ * f) = (g⁻¹ * f) * g := by
        rw [mul_inv_cancel_left, hgp_l]
      have hp' : IsParamPeriodWith s (g⁻¹ * f) (p - q) := by
        rw [isParamPeriodWith_iff_getElem]
        refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
        by_cases hiq : i < q
        · have hip : i + p < s.length := by omega
          have hf_i : f (s[i]'(by omega)) = s[i + p]'hip :=
            fact_paramPeriod_getElem hp (by omega)
          have hg_step : g (s[i + (p - q)]'(by omega)) = s[i + p]'hip := by
            have hidx : i + (p - q) + q = i + p := by omega
            simpa [hidx] using fact_paramPeriod_getElem hq (i := i + (p - q)) (by omega)
          rw [Equiv.Perm.mul_apply, hf_i, ← hg_step]
          simp
        · have hg_step : g (s[i - q]'(by omega)) = s[i]'(by omega) := by
            have hidx : i - q + q = i := by omega
            simpa [hidx] using fact_paramPeriod_getElem hq (i := i - q) (by omega)
          have hg_inv : g⁻¹ (s[i]'(by omega)) = s[i - q]'(by omega) := by
            rw [← hg_step]
            simp
          have hf_step : f (s[i - q]'(by omega)) = s[i + (p - q)]'hi := by
            have hidx : i - q + p = i + (p - q) := by omega
            simpa [hidx] using fact_paramPeriod_getElem hp (i := i - q) (by omega)
          rw [hgp_inv, Equiv.Perm.mul_apply, hg_inv, hf_step]
      have hgcd : Nat.gcd q (p - q) = Nat.gcd q p := by
        rw [Nat.gcd_comm q (p - q), Nat.gcd_sub_self_left (Nat.le_of_lt hqp), Nat.gcd_comm]
      rw [← hgcd]
      exact ih (q + (p - q)) (by have := hq.pos; omega) q (p - q) g (g⁻¹ * f) rfl hq hp'
        (by omega) hcomm'

/-- **Lemma 2** (`lem:prev-p-perlem1`, Lemma 3 of Apostolico and Giancarlo 2008):
if `p ∥_f s`, `q ∥_g s`, `p + q ≤ s.length`, and `f ∘ g = g ∘ f`, then `gcd p q ∥ s`. -/
theorem lemma_prev_p_perlem1 {s : List α} {f g : Equiv.Perm α} {p q : ℕ}
    (hp : IsParamPeriodWith s f p) (hq : IsParamPeriodWith s g q)
    (hlen : p + q ≤ s.length) (hcomm : (f : α → α) ∘ g = g ∘ f) :
    IsParamPeriod s (Nat.gcd p q) := by
  have hmul : f * g = g * f := by
    ext a
    exact congrFun hcomm a
  exact lemma_prev_p_perlem1_aux (p + q) p q f g rfl hp hq hlen hmul

end CommutingPeriods

section PermutationCommutativity

variable {α : Type*}

/-- **Lemma 3** (`lem:permutation`, Lemma 5 of Hamai et al. 2024):
if `2 ≤ Nat.card α` (for finite `α`) and `S : Set α` has cardinality `Nat.card α - 2`, then any
two permutations `f, g : Equiv.Perm α` satisfying `(f ∘ g) a = (g ∘ f) a` for all `a ∈ S`
commute everywhere. -/
theorem lemma_permutation [Finite α] (hcard : 2 ≤ Nat.card α) {S : Set α}
    (hS : S.ncard = Nat.card α - 2) (f g : Equiv.Perm α)
    (hcomm : ∀ a ∈ S, ((f : α → α) ∘ g) a = ((g : α → α) ∘ f) a) :
    (f : α → α) ∘ g = (g : α → α) ∘ f := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let c : Equiv.Perm α := (g * f)⁻¹ * (f * g)
  have hsign : Equiv.Perm.sign c = 1 := by
    simp only [c, map_mul, map_inv]
    rw [mul_comm (Equiv.Perm.sign g) (Equiv.Perm.sign f), inv_mul_cancel]
  have hc_fix : ∀ a ∈ S, c a = a := by
    intro a ha
    have hfg : (f * g) a = (g * f) a := hcomm a ha
    change ((g * f)⁻¹ * (f * g)) a = a
    rw [Equiv.Perm.mul_apply, hfg]
    simp
  have hcompl_card : Sᶜ.ncard = 2 := by
    apply Set.ncard_compl_of_ncard_eq_add S
    omega
  obtain ⟨x, y, hxy, hcompl_eq⟩ := Set.ncard_eq_two.1 hcompl_card
  have hx_not : x ∉ S := by
    have hx : x ∈ Sᶜ := by rw [hcompl_eq]; simp
    exact hx
  have hy_not : y ∉ S := by
    have hy : y ∈ Sᶜ := by rw [hcompl_eq]; simp
    exact hy
  have hc_mem_compl : ∀ z, z ∉ S → c z ∈ Sᶜ := by
    intro z hz hcz
    have hfix : c (c z) = c z := hc_fix (c z) hcz
    have heq : c z = z := c.injective hfix
    rw [heq] at hcz
    exact hz hcz
  have hcx : c x = x ∨ c x = y := by
    have : c x ∈ ({x, y} : Set α) := hcompl_eq ▸ hc_mem_compl x hx_not
    simpa using this
  have hcy : c y = x ∨ c y = y := by
    have : c y ∈ ({x, y} : Set α) := hcompl_eq ▸ hc_mem_compl y hy_not
    simpa using this
  rcases hcx with hcx_x | hcx_y
  · have hcy_y : c y = y := by
      rcases hcy with hcy_x | hcy_y
      · exfalso
        exact hxy (c.injective (hcx_x.trans hcy_x.symm))
      · exact hcy_y
    have hc_one : c = 1 := by
      ext a
      by_cases ha : a ∈ S
      · exact hc_fix a ha
      · have : a ∈ ({x, y} : Set α) := hcompl_eq ▸ ha
        rcases Set.mem_insert_iff.1 this with rfl | hay
        · exact hcx_x
        · rw [Set.mem_singleton_iff.1 hay]
          exact hcy_y
    have hmul : f * g = g * f := by
      have h1 : (g * f) * c = g * f := by rw [hc_one, mul_one]
      have h2 : (g * f) * c = f * g := by
        simp only [c, mul_inv_cancel_left]
      exact h2.symm.trans h1
    funext a
    exact DFunLike.congr_fun hmul a
  · have hcy_x : c y = x := by
      rcases hcy with hcy_x | hcy_y
      · exact hcy_x
      · exfalso
        exact hxy (c.injective (hcx_y.trans hcy_y.symm))
    have hc_swap : c = Equiv.swap x y := by
      ext a
      by_cases ha : a ∈ S
      · have hax : a ≠ x := fun h ↦ hx_not (h ▸ ha)
        have hay : a ≠ y := fun h ↦ hy_not (h ▸ ha)
        rw [hc_fix a ha, Equiv.swap_apply_of_ne_of_ne hax hay]
      · have : a ∈ ({x, y} : Set α) := hcompl_eq ▸ ha
        rcases Set.mem_insert_iff.1 this with rfl | hay
        · rw [hcx_y, Equiv.swap_apply_left]
        · rw [Set.mem_singleton_iff.1 hay, hcy_x, Equiv.swap_apply_right]
    have hneg : Equiv.Perm.sign c = -1 := by
      rw [hc_swap, Equiv.Perm.sign_swap hxy]
    rw [hsign] at hneg
    exact absurd hneg (by decide)

/-- Contrapositive form of Lemma 3 (`lem:permutation`): if two permutations `f`, `g` on a finite
alphabet `α` with `2 ≤ Nat.card α` do not commute, then any subset `S` on which `f ∘ g` and
`g ∘ f` agree has size at most `Nat.card α - 3`. -/
theorem ncard_le_sub_three_of_not_commute [Finite α] (hcard : 2 ≤ Nat.card α)
    {S : Set α} {f g : Equiv.Perm α}
    (hcomm : ∀ a ∈ S, ((f : α → α) ∘ g) a = ((g : α → α) ∘ f) a)
    (hnot : (f : α → α) ∘ g ≠ (g : α → α) ∘ f) :
    S.ncard + 3 ≤ Nat.card α := by
  by_contra hlt
  push Not at hlt
  have hS_ge : Nat.card α - 2 ≤ S.ncard := by omega
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_card_eq hS_ge
  exact hnot (lemma_permutation hcard hTcard f g fun a ha ↦ hcomm a (hTS ha))

end PermutationCommutativity

section SubstringAlphabet

variable {α : Type*}

private theorem ncard_add_le_of_strictMono_chain {D : ℕ → Set α}
    (hfin : ∀ j, (D j).Finite) (hsub : ∀ j, D j ⊆ D (j + 1)) :
    ∀ m, (∀ j < m, D j ≠ D (j + 1)) → (D 0).ncard + m ≤ (D m).ncard := by
  intro m
  induction m with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hne
    have hprev := ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    have hlt : (D m).ncard < (D (m + 1)).ncard := by
      have hssub : D m ⊂ D (m + 1) := ssubset_iff_subset_ne.2 ⟨hsub m, hne m (Nat.lt_succ_self m)⟩
      exact Set.ncard_lt_ncard hssub (hfin (m + 1))
    omega

/-- **Lemma 6** (`lem:substr-character-occ`, Lemma 4 of Hamai et al. 2024):
if `p ∥ s`, `s'` is a substring of `s`, `1 ≤ k ≤ |Σ_s|`, and `p * (k - 1) + 1 ≤ s'.length`,
then `k ≤ |Σ_{s'}|`. -/
theorem lemma_substr_character_occ {s s' : List α} {p k : ℕ}
    (hp : IsParamPeriod s p) (hsub : s' <:+: s)
    (hk1 : 1 ≤ k) (hks : k ≤ (stringAlphabet s).ncard)
    (hlen : p * (k - 1) + 1 ≤ s'.length) :
    k ≤ (stringAlphabet s').ncard := by
  obtain ⟨f, hf⟩ := hp.exists_perm
  have hp_pos : 1 ≤ p := hf.pos
  by_contra hlt
  push Not at hlt
  let D : ℕ → Set α := fun j ↦ stringAlphabet (s'.take (j * p + 1))
  have hD_fin : ∀ j, (D j).Finite := fun j ↦ finite_stringAlphabet _
  have hD_mono : ∀ j, D j ⊆ D (j + 1) := by
    intro j a ha
    rw [mem_stringAlphabet_iff] at ha ⊢
    have hlen_le : j * p + 1 ≤ (j + 1) * p + 1 := by
      have : j * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ j)
      omega
    have hpref : s'.take (j * p + 1) <+: s'.take ((j + 1) * p + 1) := by
      have heq : (s'.take ((j + 1) * p + 1)).take (j * p + 1) = s'.take (j * p + 1) := by
        rw [List.take_take, Nat.min_eq_left hlen_le]
      rw [← heq]
      exact List.take_prefix _ _
    exact hpref.subset ha
  have hs'_pos : 1 ≤ s'.length := by omega
  have hD0_pos : 1 ≤ (D 0).ncard := by
    simpa [D] using
      Nat.succ_le_of_lt (stringAlphabet_take_ncard_pos (s := s') (k := 1) le_rfl hs'_pos)
  have hD_le_s' : ∀ j, (D j).ncard ≤ (stringAlphabet s').ncard := fun j ↦
    Set.ncard_le_ncard (stringAlphabet_take_subset s' _) (finite_stringAlphabet s')
  have hex_eq : ∃ j < k - 1, D j = D (j + 1) := by
    by_contra hno
    push Not at hno
    have hbound := ncard_add_le_of_strictMono_chain hD_fin hD_mono (k - 1) hno
    have hDk := hD_le_s' (k - 1)
    omega
  obtain ⟨j, hj, hDj_eq⟩ := hex_eq
  have hstep_len : (j + 1) * p + 1 ≤ s'.length := by
    have hmul : (j + 1) * p ≤ (k - 1) * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.mul_comm] at hlen
    omega
  have hp_le_s' : p ≤ s'.length := by
    have : p ≤ (j + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos j)
    omega
  have hf_sub : IsParamPeriodWith s' f p := hf.infix hsub hp_le_s'
  have hf_img_sub : f '' D j ⊆ D j := by
    rintro b ⟨a, ha, rfl⟩
    rw [mem_stringAlphabet_iff] at ha
    obtain ⟨r, hr_len, hr_eq⟩ := List.getElem_of_mem ha
    rw [List.length_take] at hr_len
    have hr_lt : r < j * p + 1 := by omega
    have hr_s' : r < s'.length := by omega
    rw [List.getElem_take] at hr_eq
    have hrp_lt : r + p < (j + 1) * p + 1 := by
      have : (j + 1) * p = j * p + p := Nat.succ_mul j p
      omega
    have hshift : f (s'[r]'hr_s') = s'[r + p]'(by omega) :=
      fact_paramPeriod_getElem hf_sub (by omega)
    rw [hr_eq] at hshift
    rw [hDj_eq, mem_stringAlphabet_iff]
    have hmem_take : (s'.take ((j + 1) * p + 1))[r + p]'(by rw [List.length_take]; omega) ∈
        s'.take ((j + 1) * p + 1) :=
      List.getElem_mem _
    rw [List.getElem_take] at hmem_take
    rw [hshift]
    exact hmem_take
  have hf_img_eq : f '' D j = D j :=
    Set.eq_of_subset_of_ncard_le hf_img_sub
      (by rw [Set.ncard_image_of_injective _ f.injective]) (hD_fin j)
  have hf_inv_mem : ∀ a ∈ D j, f⁻¹ a ∈ D j := by
    intro a ha
    rw [← hf_img_eq] at ha
    rcases ha with ⟨b, hb, rfl⟩
    simpa using hb
  obtain ⟨u, v, huv⟩ := hsub
  have huv_len : u.length + s'.length + v.length = s.length := by
    rw [← huv]
    simp only [List.length_append]
  have hs_u : ∀ (r : ℕ) (hr : r < s'.length),
      s[u.length + r]'(by omega) = s'[r]'hr := by
    intro r hr
    subst huv
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have hwindow : ∀ (r : ℕ) (hr : r < p), s[u.length + r]'(by omega) ∈ D j := by
    intro r hr
    have hr_s' : r < s'.length := by omega
    rw [hs_u r hr_s', hDj_eq, mem_stringAlphabet_iff]
    have hr_take : r < (s'.take ((j + 1) * p + 1)).length := by
      rw [List.length_take]
      have : p ≤ (j + 1) * p := Nat.le_mul_of_pos_left p (Nat.succ_pos j)
      omega
    have hmem := List.getElem_mem hr_take
    rw [List.getElem_take] at hmem
    exact hmem
  have hfwd : ∀ t, u.length ≤ t → (ht : t < s.length) → s[t]'ht ∈ D j := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hut ht
      by_cases hwin : t < u.length + p
      · have hidx : u.length + (t - u.length) = t := by omega
        simpa [hidx] using hwindow (t - u.length) (by omega)
      · have hprev_mem : s[t - p]'(by omega) ∈ D j := ih (t - p) (by omega) (by omega) (by omega)
        have hshift : f (s[t - p]'(by omega)) = s[t]'ht := by
          have hidx : t - p + p = t := by omega
          simpa [hidx] using fact_paramPeriod_getElem hf (i := t - p) (by omega)
        rw [← hshift]
        exact hf_img_sub ⟨s[t - p]'(by omega), hprev_mem, rfl⟩
  have hbwd : ∀ d t, t < u.length → u.length - t = d → (ht : t < s.length) → s[t]'ht ∈ D j := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro t htu hd ht
      have htp_lt : t + p < s.length := by omega
      have htp_mem : s[t + p]'htp_lt ∈ D j := by
        by_cases hge : u.length ≤ t + p
        · exact hfwd (t + p) hge htp_lt
        · exact ih (u.length - (t + p)) (by omega) (t + p) (by omega) rfl htp_lt
      have hshift : f (s[t]'ht) = s[t + p]'htp_lt := fact_paramPeriod_getElem hf (by omega)
      have hinv : s[t]'ht = f⁻¹ (s[t + p]'htp_lt) := by
        rw [← hshift]
        simp
      rw [hinv]
      exact hf_inv_mem _ htp_mem
  have hall : stringAlphabet s ⊆ D j := by
    intro a ha
    rw [mem_stringAlphabet_iff] at ha
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem ha
    by_cases htu : u.length ≤ t
    · exact hfwd t htu ht
    · exact hbwd (u.length - t) t (by omega) rfl ht
  have hs_le_s' : (stringAlphabet s).ncard ≤ (stringAlphabet s').ncard :=
    (Set.ncard_le_ncard hall (hD_fin j)).trans (hD_le_s' j)
  omega

end SubstringAlphabet

end Papers.arxiv_2608_21912
