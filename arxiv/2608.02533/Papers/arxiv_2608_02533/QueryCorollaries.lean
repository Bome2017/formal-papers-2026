module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02533.UnambiguousDNF

import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Query Complexity Corollaries: Certificate Complexity vs. Degree and Sensitivity

Formalization of Corollary 1.4 (`corollary:degree`, `intro.tex:148-151`) and Corollary 1.5
(`corollary:sensitivity`, `intro.tex:154-157`, `appendix.tex:127-159`) from Chirag Pabbaraju,
*Optimal Unambiguous DNFs and Alon-Saks-Seymour* (`arXiv:2608.02533`), including the full
Ben-David–Hatami–Tal (2017) desensitizing transformation and `OR_{3u}` composition.

## Main definitions

* `desensitize`: the Ben-David–Hatami–Tal 3-copy desensitizing transformation on an unambiguous DNF.
* `orCompose`: disjunction `OR_r ∘ g` of `r` independent copies of a Boolean function `g`.

## Main results

* `sensitivity_pabbarajuFun_ge`: `s(pabbarajuFun n) ≥ ⌊n/2⌋`.
* `corollary_degree` (`corollary:degree`): family with unbounded `deg(f)` and
  `deg(f)² ≤ 242 * C(f)`.
* `corollary_sensitivity` (`corollary:sensitivity`): family with unbounded `s(F)` and
  `s(F)³ ≤ 2178 * C(F)`.
-/

public section

open Finset Cslib Cslib.QueryComplexity Cslib.Logic.PL Cslib.BitString

namespace Papers.arxiv_2608_02533

/-- Lower bound on sensitivity of `pabbarajuFun`: at the indicator `1_{P_{0, S}}`, flipping any
bit in `P_{0, S}` drops the weight below `⌊n/2⌋` in every bucket, flipping the output to `false`. -/
theorem sensitivity_pabbarajuFun_ge {n : ℕ} (hn : 2 ≤ n) :
    n / 2 ≤ BitString.sensitivity (pabbarajuFun n hn) := by
  classical
  have hpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hpos⟩
  have hk_le : n / 2 ≤ (Finset.univ : Finset (Fin n)).card := by simp; omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hk_le
  let x : BitString (n * n) := fun u => decide (u ∈ pabbarajuPosSet n i₀ S)
  have hfx : pabbarajuFun n hn x = true := pabbarajuFun_indicator_eq_true hn i₀ hScard
  refine (card_le_sensitivity_of_forall_isSensitiveCoord (x := x)
    (S := pabbarajuPosSet n i₀ S) fun v hv => ?_).trans_eq' ?_
  · intro hflip
    rw [hfx] at hflip
    rw [pabbarajuFun_eq_true_iff] at hflip
    obtain ⟨j, S', hS'card, hP', _⟩ := hflip
    have hsub : pabbarajuPosSet n j S' ⊆ (pabbarajuPosSet n i₀ S).erase v := by
      intro w hw
      have h1 := hP' w hw
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self, x, decide_eq_true hv, Bool.not_true] at h1
        cases h1
      · simp only [Function.update_of_ne hwv, x, decide_eq_true_eq] at h1
        exact Finset.mem_erase.mpr ⟨hwv, h1⟩
    have hle := Finset.card_le_card hsub
    rw [card_pabbarajuPosSet, Finset.card_erase_of_mem hv, card_pabbarajuPosSet, hS'card,
      hScard] at hle
    omega
  · rw [card_pabbarajuPosSet, hScard]

/-- **Corollary 1.4 (`corollary:degree`, `intro.tex:148-151`)**: There exists a family of Boolean
functions with arbitrarily large exact degree `deg(f)` satisfying `C(f) ≥ Ω(deg(f)²)` (explicitly
`deg(f)² ≤ 242 * C(f)`). -/
theorem corollary_degree :
    ∀ D : ℕ, ∃ (m : ℕ) (f : BooleanFunction m),
      D ≤ QueryComplexity.degree f ∧
        QueryComplexity.degree f ^ 2 ≤ 242 * certificateComplexity f := by
  intro D
  let n : ℕ := max 2 (4 * D ^ 2 + 2)
  have hn : 2 ≤ n := le_max_left _ _
  refine ⟨n * n, pabbarajuFun n hn, ?_, ?_⟩
  · have hs : n / 2 ≤ BitString.sensitivity (pabbarajuFun n hn) := sensitivity_pabbarajuFun_ge hn
    have hbs := (sensitivity_le_blockSensitivity (pabbarajuFun n hn)).trans
      (blockSensitivity_le_two_mul_degree_sq (pabbarajuFun n hn))
    have hD2 : 2 * D ^ 2 ≤ n / 2 := by omega
    have hsq : D ^ 2 ≤ QueryComplexity.degree (pabbarajuFun n hn) ^ 2 := by omega
    nlinarith
  · have hdeg : QueryComplexity.degree (pabbarajuFun n hn) ≤ 11 * n :=
      (degree_le_unambiguousOneCertComplexity _).trans
        (unambiguousOneCertComplexity_le (isUnambiguous_pabbarajuDNF hn)
          (pabbarajuDNF_eval hn) (dnfWidth_pabbarajuDNF_le hn))
    have hc : n * (n - n / 2 + 1) ≤ certificateComplexity (pabbarajuFun n hn) :=
      (certificateComplexityAt_pabbarajuFun_zero_ge hn).trans
        (certificateComplexityAt_le_certificateComplexity _ _)
    have hhalf : n ^ 2 ≤ 2 * (n * (n - n / 2 + 1)) := by
      have : n ≤ 2 * (n - n / 2 + 1) := by omega
      nlinarith
    calc QueryComplexity.degree (pabbarajuFun n hn) ^ 2
        ≤ (11 * n) ^ 2 := Nat.pow_le_pow_left hdeg 2
      _ = 121 * n ^ 2 := by ring
      _ ≤ 121 * (2 * (n * (n - n / 2 + 1))) := Nat.mul_le_mul_left 121 hhalf
      _ = 242 * (n * (n - n / 2 + 1)) := by ring
      _ ≤ 242 * certificateComplexity (pabbarajuFun n hn) := Nat.mul_le_mul_left 242 hc

/-- Desensitizing transformation of Ben-David–Hatami–Tal (2017, Definition 11): given an
unambiguous DNF `φ` on `m` variables, `desensitize φ` takes three inputs `(x, y, z)` (encoded on
`3 * m` bits) and outputs `true` iff some term of `φ` is simultaneously satisfied by `x`, `y`,
and `z`. -/
@[expose] def desensitize {m : ℕ} (φ : DNF (Fin m)) : BooleanFunction (3 * m) :=
  fun w =>
    let x : BitString m := fun i => w (finProdFinEquiv (⟨0, by decide⟩, i))
    let y : BitString m := fun i => w (finProdFinEquiv (⟨1, by decide⟩, i))
    let z : BitString m := fun i => w (finProdFinEquiv (⟨2, by decide⟩, i))
    φ.any fun t => t.eval x && t.eval y && t.eval z

private theorem desensitize_eq_true_iff {m : ℕ} (φ : DNF (Fin m)) (w : BitString (3 * m)) :
    desensitize φ w = true ↔
      ∃ t ∈ φ,
        t.eval (fun i => w (finProdFinEquiv (⟨0, by decide⟩, i))) = true ∧
        t.eval (fun i => w (finProdFinEquiv (⟨1, by decide⟩, i))) = true ∧
        t.eval (fun i => w (finProdFinEquiv (⟨2, by decide⟩, i))) = true := by
  simp only [desensitize, List.any_eq_true, Bool.and_eq_true, and_assoc]

/-- Sensitivity of `desensitize φ` at any `0`-input is at most `1` when `φ` is unambiguous. -/
private theorem sensitivityAt_desensitize_false_le_one {m : ℕ} {φ : DNF (Fin m)}
    (hunamb : IsUnambiguousDNF φ) {w : BitString (3 * m)} (hw : desensitize φ w = false) :
    sensitivityAt (desensitize φ) w ≤ 1 := by
  classical
  let proj (a : Fin 3) (v : BitString (3 * m)) : BitString m :=
    fun i => v (finProdFinEquiv (a, i))
  have hproj_upd : ∀ (a b : Fin 3) (i : Fin m),
      proj a (Function.update w (finProdFinEquiv (b, i)) (!w (finProdFinEquiv (b, i)))) =
        if a = b then Function.update (proj a w) i (!(proj a w i)) else proj a w := by
    intro a b i
    funext j
    by_cases hab : a = b
    · subst hab
      by_cases hji : j = i
      · subst hji; simp [proj]
      · have hne : finProdFinEquiv (a, j) ≠ finProdFinEquiv (a, i) := fun h =>
          hji (Prod.mk.inj (finProdFinEquiv.injective h)).2
        simp [proj, hne, hji]
    · have hne : finProdFinEquiv (a, j) ≠ finProdFinEquiv (b, i) := fun h =>
        hab (Prod.mk.inj (finProdFinEquiv.injective h)).1
      simp [proj, hab, hne]
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  have hp' : desensitize φ (Function.update w p (!w p)) = true := by
    cases h : desensitize φ (Function.update w p (!w p))
    · exact False.elim (mem_sensitiveCoords.mp hp (h.trans hw.symm))
    · rfl
  have hq' : desensitize φ (Function.update w q (!w q)) = true := by
    cases h : desensitize φ (Function.update w q (!w q))
    · exact False.elim (mem_sensitiveCoords.mp hq (h.trans hw.symm))
    · rfl
  obtain ⟨⟨ap, ip⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨aq, iq⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [desensitize_eq_true_iff] at hp' hq'
  obtain ⟨tp, htp_mem, hp0, hp1, hp2⟩ := hp'
  obtain ⟨tq, htq_mem, hq0, hq1, hq2⟩ := hq'
  obtain ⟨idxp, hidxp, rfl⟩ := List.getElem_of_mem htp_mem
  obtain ⟨idxq, hidxq, rfl⟩ := List.getElem_of_mem htq_mem
  have hsat_p : ∀ a : Fin 3, a ≠ ap → (φ[idxp]).eval (proj a w) = true := by
    intro a ha
    have h012 : (φ[idxp]).eval (proj a (Function.update w (finProdFinEquiv (ap, ip))
        (!w (finProdFinEquiv (ap, ip))))) = true := by
      fin_cases a
      · exact hp0
      · exact hp1
      · exact hp2
    simp only [hproj_upd, ha, ↓reduceIte] at h012
    exact h012
  have hsat_q : ∀ a : Fin 3, a ≠ aq → (φ[idxq]).eval (proj a w) = true := by
    intro a ha
    have h012 : (φ[idxq]).eval (proj a (Function.update w (finProdFinEquiv (aq, iq))
        (!w (finProdFinEquiv (aq, iq))))) = true := by
      fin_cases a
      · exact hq0
      · exact hq1
      · exact hq2
    simp only [hproj_upd, ha, ↓reduceIte] at h012
    exact h012
  have hex_c : ∃ c : Fin 3, c ≠ ap ∧ c ≠ aq := by
    fin_cases ap <;> fin_cases aq <;> first
      | exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨1, by decide⟩, by decide, by decide⟩
      | exact ⟨⟨2, by decide⟩, by decide, by decide⟩
  obtain ⟨c, hcp, hcq⟩ := hex_c
  have hidx_eq : (⟨idxp, hidxp⟩ : Fin φ.length) = ⟨idxq, hidxq⟩ :=
    hunamb (proj c w) ⟨idxp, hidxp⟩ ⟨idxq, hidxq⟩ (hsat_p c hcp) (hsat_q c hcq)
  have hidx_val : idxp = idxq := congrArg Fin.val hidx_eq
  subst hidx_val
  have hapq : ap = aq := by
    by_contra hne
    have hall : ∀ a : Fin 3, (φ[idxp]).eval (proj a w) = true := fun a =>
      if h : a = ap then h ▸ hsat_q ap hne else hsat_p a h
    have htrue : desensitize φ w = true :=
      (desensitize_eq_true_iff φ w).mpr ⟨φ[idxp], List.getElem_mem _,
        hall ⟨0, by decide⟩, hall ⟨1, by decide⟩, hall ⟨2, by decide⟩⟩
    rw [hw] at htrue
    cases htrue
  subst hapq
  have hfail : ¬ (φ[idxp]).eval (proj ap w) = true := by
    intro hok
    have hall : ∀ a : Fin 3, (φ[idxp]).eval (proj a w) = true := fun a =>
      if h : a = ap then h ▸ hok else hsat_p a h
    have htrue : desensitize φ w = true :=
      (desensitize_eq_true_iff φ w).mpr ⟨φ[idxp], List.getElem_mem _,
        hall ⟨0, by decide⟩, hall ⟨1, by decide⟩, hall ⟨2, by decide⟩⟩
    rw [hw] at htrue
    cases htrue
  rw [Term.eval_eq_true_iff] at hfail
  push Not at hfail
  obtain ⟨l, hl, hxl⟩ := hfail
  have hp_ap : (φ[idxp]).eval (Function.update (proj ap w) ip (!(proj ap w ip))) = true := by
    have h012 : (φ[idxp]).eval (proj ap (Function.update w (finProdFinEquiv (ap, ip))
        (!w (finProdFinEquiv (ap, ip))))) = true := by
      fin_cases ap
      · exact hp0
      · exact hp1
      · exact hp2
    simpa only [hproj_upd, ↓reduceIte] using h012
  have hq_ap : (φ[idxp]).eval (Function.update (proj ap w) iq (!(proj ap w iq))) = true := by
    have h012 : (φ[idxp]).eval (proj ap (Function.update w (finProdFinEquiv (ap, iq))
        (!w (finProdFinEquiv (ap, iq))))) = true := by
      fin_cases ap
      · exact hq0
      · exact hq1
      · exact hq2
    simpa only [hproj_upd, ↓reduceIte] using h012
  have hlp : l.1 = ip := by
    by_contra hne
    have := (Term.eval_eq_true_iff _ _).mp hp_ap l hl
    rw [Function.update_of_ne hne] at this
    exact hxl this
  have hlq : l.1 = iq := by
    by_contra hne
    have := (Term.eval_eq_true_iff _ _).mp hq_ap l hl
    rw [Function.update_of_ne hne] at this
    exact hxl this
  rw [← hlp, hlq]

/-- Sensitivity of `desensitize φ` at any `1`-input is at most `3 * dnfWidth φ`. -/
private theorem sensitivityAt_desensitize_true_le {m : ℕ} {φ : DNF (Fin m)}
    {w : BitString (3 * m)} (hw : desensitize φ w = true) :
    sensitivityAt (desensitize φ) w ≤ 3 * dnfWidth φ := by
  classical
  obtain ⟨t, ht, h0, h1, h2⟩ := (desensitize_eq_true_iff φ w).mp hw
  let vars : Finset (Fin m) := (t.map Prod.fst).toFinset
  let S : Finset (Fin (3 * m)) :=
    ((Finset.univ : Finset (Fin 3)) ×ˢ vars).image finProdFinEquiv
  have hsub : sensitiveCoords (desensitize φ) w ⊆ S := by
    intro p hp
    have hsens : desensitize φ (Function.update w p (!w p)) ≠ true :=
      fun h => mem_sensitiveCoords.mp hp (h.trans hw.symm)
    by_contra hpS
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    have hi_not : i ∉ vars := fun hiv =>
      hpS (Finset.mem_image.mpr ⟨(a, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hiv⟩, rfl⟩)
    have hl_ne : ∀ l ∈ t, l.1 ≠ i := fun l hl hli =>
      hi_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, hli⟩))
    have hterm_stay : ∀ (c : Fin 3),
        t.eval (fun j => w (finProdFinEquiv (c, j))) = true →
        t.eval (fun j => Function.update w (finProdFinEquiv (a, i))
          (!w (finProdFinEquiv (a, i))) (finProdFinEquiv (c, j))) = true := by
      intro c hc
      rw [Term.eval_eq_true_iff]
      intro l hl
      have hne : finProdFinEquiv (c, l.1) ≠ finProdFinEquiv (a, i) := fun h =>
        hl_ne l hl (Prod.mk.inj (finProdFinEquiv.injective h)).2
      rw [Function.update_of_ne hne]
      exact (Term.eval_eq_true_iff _ t).mp hc l hl
    have hstay : desensitize φ (Function.update w (finProdFinEquiv (a, i))
        (!w (finProdFinEquiv (a, i)))) = true := by
      rw [desensitize_eq_true_iff]
      exact ⟨t, ht, hterm_stay ⟨0, by decide⟩ h0, hterm_stay ⟨1, by decide⟩ h1,
        hterm_stay ⟨2, by decide⟩ h2⟩
    exact hsens hstay
  calc sensitivityAt (desensitize φ) w
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin 3)) ×ˢ vars).card := Finset.card_image_le
    _ = 3 * vars.card := by simp
    _ ≤ 3 * dnfWidth φ := Nat.mul_le_mul_left 3
        ((List.toFinset_card_le _).trans ((List.length_map _).le.trans (length_le_dnfWidth ht)))

/-- **Ben-David–Hatami–Tal (2017, Lemma 12)**: `C₀(desensitize φ) ≥ C₀(φ.eval)`. -/
private theorem zeroCertComplexity_desensitize_ge {m : ℕ} {φ : DNF (Fin m)}
    (x : BitString m) (hx : φ.eval x = false) :
    certificateComplexityAt (fun σ => φ.eval σ) x ≤
      certificateComplexityAt (desensitize φ) (fun p => x (finProdFinEquiv.symm p).2) := by
  classical
  let wx : BitString (3 * m) := fun p => x (finProdFinEquiv.symm p).2
  have hwx_proj : ∀ a : Fin 3, (fun i => wx (finProdFinEquiv (a, i))) = x := fun a => by
    funext i; simp only [wx, Equiv.symm_apply_apply]
  have hwx : desensitize φ wx = false := by
    rw [← Bool.not_eq_true, desensitize_eq_true_iff]
    rintro ⟨t, ht, h0, _, _⟩
    rw [hwx_proj ⟨0, by decide⟩] at h0
    have := (DNF.eval_eq_true_iff x φ).mpr ⟨t, ht, h0⟩
    rw [hx] at this
    cases this
  refine le_certificateComplexityAt fun S hS => ?_
  let T : Finset (Fin m) := S.image fun p => (finProdFinEquiv.symm p).2
  have hTcert : IsCertificate (fun σ => φ.eval σ) x T := by
    intro y hy
    change φ.eval y = φ.eval x
    rw [hx, ← Bool.not_eq_true, DNF.eval_eq_true_iff]
    rintro ⟨t, ht, hty⟩
    let wy : BitString (3 * m) := fun p => y (finProdFinEquiv.symm p).2
    have hwy_proj : ∀ a : Fin 3, (fun i => wy (finProdFinEquiv (a, i))) = y := fun a => by
      funext i; simp only [wy, Equiv.symm_apply_apply]
    have hwy_eq : ∀ p ∈ S, wy p = wx p := fun p hp =>
      hy _ (Finset.mem_image_of_mem _ hp)
    have hwy0 : desensitize φ wy = false := (hS wy hwy_eq).trans hwx
    have hwy1 : desensitize φ wy = true :=
      (desensitize_eq_true_iff φ wy).mpr ⟨t, ht,
        by rw [hwy_proj ⟨0, by decide⟩]; exact hty,
        by rw [hwy_proj ⟨1, by decide⟩]; exact hty,
        by rw [hwy_proj ⟨2, by decide⟩]; exact hty⟩
    rw [hwy0] at hwy1
    cases hwy1
  exact (certificateComplexityAt_le hTcert).trans Finset.card_image_le

/-- Disjunction `OR_r ∘ g` of `r` independent copies of `g : BooleanFunction m`. -/
@[expose] def orCompose {m : ℕ} (r : ℕ) (g : BooleanFunction m) : BooleanFunction (r * m) :=
  fun z => decide (∃ b : Fin r, g (fun i => z (finProdFinEquiv (b, i))) = true)

private theorem orCompose_eq_true_iff {m r : ℕ} (g : BooleanFunction m) (z : BitString (r * m)) :
    orCompose r g z = true ↔ ∃ b : Fin r, g (fun i => z (finProdFinEquiv (b, i))) = true := by
  simp [orCompose]

private theorem sensitivity_orCompose_le {m r u : ℕ} {g : BooleanFunction m}
    (h0 : ∀ w, g w = false → sensitivityAt g w ≤ 1)
    (h1 : ∀ w, g w = true → sensitivityAt g w ≤ u) :
    BitString.sensitivity (orCompose r g) ≤ max r u := by
  classical
  refine Finset.sup_le fun z _ => ?_
  let block (b : Fin r) (v : BitString (r * m)) : BitString m :=
    fun i => v (finProdFinEquiv (b, i))
  have hblock_upd : ∀ (b c : Fin r) (i : Fin m),
      block b (Function.update z (finProdFinEquiv (c, i)) (!z (finProdFinEquiv (c, i)))) =
        if b = c then Function.update (block b z) i (!(block b z i)) else block b z := by
    intro b c i
    funext j
    by_cases hbc : b = c
    · subst hbc
      by_cases hji : j = i
      · subst hji; simp [block]
      · have hne : finProdFinEquiv (b, j) ≠ finProdFinEquiv (b, i) := fun h =>
          hji (Prod.mk.inj (finProdFinEquiv.injective h)).2
        simp [block, hne, hji]
    · have hne : finProdFinEquiv (b, j) ≠ finProdFinEquiv (c, i) := fun h =>
        hbc (Prod.mk.inj (finProdFinEquiv.injective h)).1
      simp [block, hbc, hne]
  cases hz : orCompose r g z
  · have hall : ∀ b : Fin r, g (block b z) = false := fun b => by
      rw [← Bool.not_eq_true]
      intro hb
      have := (orCompose_eq_true_iff g z).mpr ⟨b, hb⟩
      rw [hz] at this
      cases this
    have hsub : sensitiveCoords (orCompose r g) z ⊆
        Finset.univ.biUnion fun b : Fin r =>
          (sensitiveCoords g (block b z)).image fun i => finProdFinEquiv (b, i) := by
      intro p hp
      obtain ⟨⟨b, i⟩, rfl⟩ := finProdFinEquiv.surjective p
      have hsens : orCompose r g (Function.update z (finProdFinEquiv (b, i))
          (!z (finProdFinEquiv (b, i)))) = true := by
        cases h : orCompose r g (Function.update z (finProdFinEquiv (b, i))
            (!z (finProdFinEquiv (b, i))))
        · exact False.elim (mem_sensitiveCoords.mp hp (h.trans hz.symm))
        · rfl
      obtain ⟨c, hc⟩ := (orCompose_eq_true_iff g _).mp hsens
      have hcb : c = b := by
        by_contra hne
        have : g (block c z) = true := by simpa [block, hblock_upd, hne] using hc
        rw [hall c] at this
        cases this
      subst hcb
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image.mpr ⟨i, ?_, rfl⟩⟩
      refine mem_sensitiveCoords.mpr fun hfl => ?_
      rw [hall c] at hfl
      have : g (Function.update (block c z) i (!(block c z i))) = true := by
        simpa [block, hblock_upd] using hc
      rw [this] at hfl
      cases hfl
    calc sensitivityAt (orCompose r g) z
        ≤ (Finset.univ.biUnion fun b : Fin r =>
            (sensitiveCoords g (block b z)).image fun i => finProdFinEquiv (b, i)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b : Fin r,
            ((sensitiveCoords g (block b z)).image fun i => finProdFinEquiv (b, i)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b : Fin r, sensitivityAt g (block b z) :=
          Finset.sum_le_sum fun b _ => Finset.card_image_le
      _ ≤ ∑ _b : Fin r, 1 := Finset.sum_le_sum fun b _ => h0 (block b z) (hall b)
      _ = r := by simp
      _ ≤ max r u := le_max_left _ _
  · obtain ⟨b₀, hb₀⟩ := (orCompose_eq_true_iff g z).mp hz
    by_cases htwo : ∃ b₁ : Fin r, b₁ ≠ b₀ ∧ g (block b₁ z) = true
    · obtain ⟨b₁, hne, hb₁⟩ := htwo
      have hemp : sensitiveCoords (orCompose r g) z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hsens : orCompose r g (Function.update z (finProdFinEquiv (c, i))
            (!z (finProdFinEquiv (c, i)))) ≠ true :=
          fun h => mem_sensitiveCoords.mp hp (h.trans hz.symm)
        refine hsens ((orCompose_eq_true_iff g _).mpr ?_)
        by_cases hcb : c = b₀
        · refine ⟨b₁, ?_⟩
          have : b₁ ≠ c := hcb ▸ hne
          simpa [block, hblock_upd, this] using hb₁
        · refine ⟨b₀, ?_⟩
          have : b₀ ≠ c := Ne.symm hcb
          simpa [block, hblock_upd, this] using hb₀
      change (sensitiveCoords (orCompose r g) z).card ≤ _
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · push Not at htwo
      have hsub : sensitiveCoords (orCompose r g) z ⊆
          (sensitiveCoords g (block b₀ z)).image fun i => finProdFinEquiv (b₀, i) := by
        intro p hp
        obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective p
        have hsens : orCompose r g (Function.update z (finProdFinEquiv (c, i))
            (!z (finProdFinEquiv (c, i)))) ≠ true :=
          fun h => mem_sensitiveCoords.mp hp (h.trans hz.symm)
        have hcb : c = b₀ := by
          by_contra hne
          refine hsens ((orCompose_eq_true_iff g _).mpr ⟨b₀, ?_⟩)
          have : b₀ ≠ c := Ne.symm hne
          simpa [block, hblock_upd, this] using hb₀
        subst hcb
        refine Finset.mem_image.mpr ⟨i, mem_sensitiveCoords.mpr ?_, rfl⟩
        intro htrue
        refine hsens ((orCompose_eq_true_iff g _).mpr ⟨c, ?_⟩)
        change g (block c _) = true
        simp only [hblock_upd, ↓reduceIte]
        exact htrue.trans hb₀
      calc sensitivityAt (orCompose r g) z
          ≤ ((sensitiveCoords g (block b₀ z)).image fun i => finProdFinEquiv (b₀, i)).card :=
            Finset.card_le_card hsub
        _ ≤ sensitivityAt g (block b₀ z) := Finset.card_image_le
        _ ≤ u := h1 (block b₀ z) hb₀
        _ ≤ max r u := le_max_right _ _

private theorem zeroCertComplexity_orCompose_ge {m r : ℕ} {g : BooleanFunction m}
    (w : BitString m) (hw : g w = false) :
    r * certificateComplexityAt g w ≤
      certificateComplexityAt (orCompose r g) (fun p => w (finProdFinEquiv.symm p).2) := by
  classical
  let z : BitString (r * m) := fun p => w (finProdFinEquiv.symm p).2
  have hz_proj : ∀ b : Fin r, (fun i => z (finProdFinEquiv (b, i))) = w := fun b => by
    funext i; simp only [z, Equiv.symm_apply_apply]
  have hz : orCompose r g z = false := by
    rw [← Bool.not_eq_true, orCompose_eq_true_iff]
    rintro ⟨b, hb⟩
    rw [hz_proj b, hw] at hb
    cases hb
  refine le_certificateComplexityAt fun S hS => ?_
  let slice (b : Fin r) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m => finProdFinEquiv (b, i) ∈ S
  have hcert : ∀ b : Fin r, IsCertificate g w (slice b) := by
    intro b w' hw'
    rw [hw, ← Bool.not_eq_true]
    intro hgw'
    let z' : BitString (r * m) := fun p =>
      if (finProdFinEquiv.symm p).1 = b then w' (finProdFinEquiv.symm p).2 else z p
    have hz'S : ∀ p ∈ S, z' p = z p := fun p hp => by
      simp only [z']
      split_ifs with hpb
      · have hmem : (finProdFinEquiv.symm p).2 ∈ slice b := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have : finProdFinEquiv (b, (finProdFinEquiv.symm p).2) = p := by
            rw [← hpb, Prod.mk.eta, Equiv.apply_symm_apply]
          rwa [this]
        exact hw' _ hmem
      · rfl
    have hz'0 : orCompose r g z' = false := (hS z' hz'S).trans hz
    have hz'_proj : (fun i => z' (finProdFinEquiv (b, i))) = w' := by
      funext i; simp only [z', Equiv.symm_apply_apply, ↓reduceIte]
    have hz'1 : orCompose r g z' = true :=
      (orCompose_eq_true_iff g z').mpr ⟨b, by rw [hz'_proj]; exact hgw'⟩
    rw [hz'0] at hz'1
    cases hz'1
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun b => (slice b).image fun i => finProdFinEquiv (b, i)) := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨i₂, _, h2⟩ := Finset.mem_image.mp hp₂
    exact hne (Prod.mk.inj (finProdFinEquiv.injective h2)).1.symm
  have hsub : (Finset.univ.biUnion fun b : Fin r =>
      (slice b).image fun i => finProdFinEquiv (b, i)) ⊆ S := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpb
    exact (Finset.mem_filter.mp hi).2
  calc r * certificateComplexityAt g w
      = ∑ _b : Fin r, certificateComplexityAt g w := by simp
    _ ≤ ∑ b : Fin r, (slice b).card :=
        Finset.sum_le_sum fun b _ => certificateComplexityAt_le (hcert b)
    _ = ∑ b : Fin r, ((slice b).image fun i => finProdFinEquiv (b, i)).card :=
        Finset.sum_congr rfl fun b _ =>
          (Finset.card_image_of_injective _ fun _ _ h =>
            (Prod.mk.inj (finProdFinEquiv.injective h)).2).symm
    _ = (Finset.univ.biUnion fun b : Fin r =>
          (slice b).image fun i => finProdFinEquiv (b, i)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Corollary 1.5 (`corollary:sensitivity`, `intro.tex:154-157`, `appendix.tex:127-159`)**: There
exists a family of Boolean functions `F` with arbitrarily large sensitivity `s(F)` satisfying
`C(F) ≥ Ω(s(F)³)` (explicitly `s(F)³ ≤ 2178 * C(F)`). -/
theorem corollary_sensitivity :
    ∀ S₀ : ℕ, ∃ (m : ℕ) (F : BooleanFunction m),
      S₀ ≤ BitString.sensitivity F ∧
        BitString.sensitivity F ^ 3 ≤ 2178 * certificateComplexity F := by
  intro S₀
  let n : ℕ := max 2 (2 * S₀ + 2)
  have hn : 2 ≤ n := le_max_left _ _
  let φ := pabbarajuDNF n hn
  let g := desensitize φ
  let r : ℕ := 33 * n
  let F := orCompose r g
  refine ⟨r * (3 * (n * n)), F, ?_, ?_⟩
  · have hpos : 0 < n := by omega
    have hrpos : 0 < r := by omega
    let i₀ : Fin n := ⟨0, hpos⟩
    obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
    let x1 : BitString (n * n) := fun u => decide (u ∈ pabbarajuPosSet n i₀ S)
    let w1 : BitString (3 * (n * n)) := fun p => x1 (finProdFinEquiv.symm p).2
    let z1 : BitString (r * (3 * (n * n))) := fun q =>
      if (finProdFinEquiv.symm q).1 = ⟨0, hrpos⟩ then w1 (finProdFinEquiv.symm q).2 else false
    have hw1_proj : ∀ a : Fin 3, (fun i => w1 (finProdFinEquiv (a, i))) = x1 := fun a => by
      funext i; simp only [w1, Equiv.symm_apply_apply]
    have hgw1 : g w1 = true := by
      rw [desensitize_eq_true_iff]
      have hx1 : φ.eval x1 = true :=
        (pabbarajuDNF_eval hn x1).trans (pabbarajuFun_indicator_eq_true hn i₀ hScard)
      obtain ⟨t, ht, htx⟩ := (DNF.eval_eq_true_iff x1 φ).mp hx1
      exact ⟨t, ht, by rw [hw1_proj]; exact htx, by rw [hw1_proj]; exact htx,
        by rw [hw1_proj]; exact htx⟩
    have hg0 : g (fun _ => false) = false := by
      rw [← Bool.not_eq_true, desensitize_eq_true_iff]
      rintro ⟨t, ht, h0, _, _⟩
      have h1 : φ.eval (fun _ => false) = true := (DNF.eval_eq_true_iff _ φ).mpr ⟨t, ht, h0⟩
      have h2 : φ.eval (fun _ => false) = false :=
        (pabbarajuDNF_eval hn _).trans (pabbarajuFun_zero hn)
      rw [h1] at h2
      cases h2
    have hz1_0 : (fun i => z1 (finProdFinEquiv (⟨0, hrpos⟩, i))) = w1 := by
      funext i; simp only [z1, Equiv.symm_apply_apply, ↓reduceIte]
    have hFz1 : F z1 = true :=
      (orCompose_eq_true_iff g z1).mpr ⟨⟨0, hrpos⟩, by rw [hz1_0]; exact hgw1⟩
    let sensEmb : Fin (n * n) ↪ Fin (r * (3 * (n * n))) :=
      ⟨fun u => finProdFinEquiv (⟨0, hrpos⟩, finProdFinEquiv (⟨0, by decide⟩, u)), fun u₁ u₂ h =>
        (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj (finProdFinEquiv.injective h)).2)).2⟩
    have hsens : ∀ q ∈ (pabbarajuPosSet n i₀ S).map sensEmb, IsSensitiveCoord F z1 q := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
      intro hflF
      rw [hFz1] at hflF
      rw [orCompose_eq_true_iff] at hflF
      obtain ⟨b, hb⟩ := hflF
      by_cases hb0 : b = ⟨0, hrpos⟩
      · subst hb0
        rw [desensitize_eq_true_iff] at hb
        obtain ⟨t, ht, h0, _, _⟩ := hb
        have hfl : φ.eval (Function.update x1 v (!x1 v)) = true := by
          rw [DNF.eval_eq_true_iff]
          refine ⟨t, ht, ?_⟩
          have harg : Function.update x1 v (!x1 v) =
              fun i => Function.update z1 (sensEmb v) (!z1 (sensEmb v))
                (finProdFinEquiv (⟨0, hrpos⟩, finProdFinEquiv (⟨0, by decide⟩, i))) := by
            funext u
            by_cases huv : u = v
            · subst huv
              have h1 : finProdFinEquiv (⟨0, hrpos⟩, finProdFinEquiv (⟨0, by decide⟩, u)) =
                  sensEmb u := rfl
              have hz1_u : z1 (sensEmb u) = x1 u := by
                change (if (finProdFinEquiv.symm (finProdFinEquiv (⟨0, hrpos⟩,
                  finProdFinEquiv (⟨0, by decide⟩, u)))).1 = ⟨0, hrpos⟩ then
                  w1 (finProdFinEquiv.symm (finProdFinEquiv (⟨0, hrpos⟩,
                    finProdFinEquiv (⟨0, by decide⟩, u)))).2 else false) = x1 u
                simp only [Equiv.symm_apply_apply, ↓reduceIte, w1]
              rw [h1, Function.update_self, Function.update_self, hz1_u]
            · have hne : finProdFinEquiv (⟨0, hrpos⟩, finProdFinEquiv (⟨0, by decide⟩, u)) ≠
                  sensEmb v := fun h => huv (sensEmb.injective h)
              rw [Function.update_of_ne huv, Function.update_of_ne hne]
              simp only [z1, w1, Equiv.symm_apply_apply, ↓reduceIte]
          rw [harg]
          exact h0
        have hfl' : pabbarajuFun n hn (Function.update x1 v (!x1 v)) = true :=
          (pabbarajuDNF_eval hn _).symm.trans hfl
        rw [pabbarajuFun_eq_true_iff] at hfl'
        obtain ⟨j, S', hS'c, hP', _⟩ := hfl'
        have hsub : pabbarajuPosSet n j S' ⊆ (pabbarajuPosSet n i₀ S).erase v := by
          intro w hw
          have h1 := hP' w hw
          by_cases hwv : w = v
          · subst hwv
            simp only [Function.update_self, x1, decide_eq_true hv, Bool.not_true] at h1
            cases h1
          · simp only [Function.update_of_ne hwv, x1, decide_eq_true_eq] at h1
            exact Finset.mem_erase.mpr ⟨hwv, h1⟩
        have hle := Finset.card_le_card hsub
        rw [card_pabbarajuPosSet, Finset.card_erase_of_mem hv, card_pabbarajuPosSet, hS'c,
          hScard] at hle
        omega
      · have hzero : (fun i => Function.update z1 (sensEmb v) (!z1 (sensEmb v))
            (finProdFinEquiv (b, i))) = fun _ => false := by
          funext i
          have hne : finProdFinEquiv (b, i) ≠ sensEmb v := fun h =>
            hb0 (Prod.mk.inj (finProdFinEquiv.injective h)).1
          rw [Function.update_of_ne hne]
          simp only [z1, Equiv.symm_apply_apply, hb0, ↓reduceIte]
        rw [hzero, hg0] at hb
        cases hb
    have hle := card_le_sensitivity_of_forall_isSensitiveCoord hsens
    rw [Finset.card_map, card_pabbarajuPosSet, hScard] at hle
    omega
  · have h3w : 3 * dnfWidth φ ≤ 33 * n := by
      have h1 := Nat.mul_le_mul_left 3 (dnfWidth_pabbarajuDNF_le hn)
      change 3 * dnfWidth (pabbarajuDNF n hn) ≤ 33 * n
      omega
    have hsF : BitString.sensitivity F ≤ 33 * n := by
      have h := sensitivity_orCompose_le (r := r) (u := 33 * n) (g := g)
        (fun w hw => sensitivityAt_desensitize_false_le_one (isUnambiguous_pabbarajuDNF hn) hw)
        (fun w hw => (sensitivityAt_desensitize_true_le hw).trans h3w)
      simpa [r] using h
    have hwx : g (fun _ => false) = false := by
      rw [← Bool.not_eq_true, desensitize_eq_true_iff]
      rintro ⟨t, ht, h0, _, _⟩
      have h1 : φ.eval (fun _ => false) = true := (DNF.eval_eq_true_iff _ φ).mpr ⟨t, ht, h0⟩
      have h2 : φ.eval (fun _ => false) = false :=
        (pabbarajuDNF_eval hn _).trans (pabbarajuFun_zero hn)
      rw [h1] at h2
      cases h2
    have hcert_eq : certificateComplexityAt (fun σ => φ.eval σ) (fun _ => false) =
        certificateComplexityAt (pabbarajuFun n hn) (fun _ => false) := by
      rw [pabbarajuDNF_eval_eq_fun hn]
    have hc_g : n * (n - n / 2 + 1) ≤ certificateComplexityAt g (fun _ => false) := by
      have h1 := zeroCertComplexity_desensitize_ge (φ := φ) (fun _ => false)
        ((pabbarajuDNF_eval hn _).trans (pabbarajuFun_zero hn))
      rw [hcert_eq] at h1
      exact (certificateComplexityAt_pabbarajuFun_zero_ge hn).trans h1
    have hc_F : r * (n * (n - n / 2 + 1)) ≤ certificateComplexity F :=
      (Nat.mul_le_mul_left r hc_g).trans
        ((zeroCertComplexity_orCompose_ge (r := r) (fun _ => false) hwx).trans
          (certificateComplexityAt_le_certificateComplexity F _))
    have hhalf : n ^ 2 ≤ 2 * (n * (n - n / 2 + 1)) := by
      have : n ≤ 2 * (n - n / 2 + 1) := by omega
      nlinarith
    calc BitString.sensitivity F ^ 3
        ≤ (33 * n) ^ 3 := Nat.pow_le_pow_left hsF 3
      _ = 1089 * (33 * n * n ^ 2) := by ring
      _ ≤ 1089 * (33 * n * (2 * (n * (n - n / 2 + 1)))) :=
          Nat.mul_le_mul_left 1089 (Nat.mul_le_mul_left (33 * n) hhalf)
      _ = 2178 * (r * (n * (n - n / 2 + 1))) := by simp [r]; ring
      _ ≤ 2178 * certificateComplexity F := Nat.mul_le_mul_left 2178 hc_F

end Papers.arxiv_2608_02533
