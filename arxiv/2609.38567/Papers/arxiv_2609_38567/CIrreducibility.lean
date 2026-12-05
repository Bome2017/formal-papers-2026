module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Hylock, Matthew C. Lettington, Karl
   Michael Schmidt, "On c-polynomial factorisations", arXiv:2609.38567,
   https://arxiv.org/abs/2609.38567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_38567.CPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Block Reduction and $c$-Irreducibility of $c$-Polynomials

This module establishes the Huxley--Lettington--Schmidt Euclidean single-step block reduction for
factorisations of $C_{\langle n \rangle}(x)$ in $\mathbb{Z}[x]$, characterises the
$c$-irreducibility of $C_{\langle f \rangle}(x^a)$ (together with the $a = 0$ boundary erratum),
contrasts $1 + x^2$ over $\mathbb{Z}[x]$ and $\mathbb{Z}_2[x]$, and constructs explicit
counterexamples at $n = 12$ and $n = 24$ to Lemma 1 of Carlitz and Moser (1966) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_38567.cPoly_eq_comp_X_pow_of_dvd`,
  `Papers.arxiv_2609_38567.cPoly_prod_consecCPoly_step`: divisibility extraction and unique
  Euclidean single-step reduction of $\prod_i C_{B_i}(x) = C_{\langle n \rangle}(x)$ in
  $\mathbb{Z}[x]$.
* `Papers.arxiv_2609_38567.isCIrreducible_consecCPoly_iff`,
  `Papers.arxiv_2609_38567.isCIrreducible_comp_X_pow_iff_of_eval_zero_eq_one`,
  `Papers.arxiv_2609_38567.isCIrreducible_consecCPoly_comp_X_pow_iff`,
  `Papers.arxiv_2609_38567.isCIrreducible_consecCPoly_comp_X_pow_iff_of_one_lt`,
  `Papers.arxiv_2609_38567.lemma2_counterexample_at_zero`: $c$-irreducibility of
  $C_{\langle f \rangle}(x^a)$ for $a \ge 1$ and $a = 0$ counterexamples.
* `Papers.arxiv_2609_38567.isCIrreducible_one_add_X_sq_int`,
  `Papers.arxiv_2609_38567.not_isCIrreducible_one_add_X_sq_zmod2`: $1 + x^2$ over $\mathbb{Z}$
  vs $\mathbb{Z}_2$.
* `Papers.arxiv_2609_38567.carlitzMoser_lemma1_counterexample_twelve`,
  `Papers.arxiv_2609_38567.carlitzMoser_counterexample_twentyFour`: counterexamples at $n = 12$
  and $n = 24$ to Lemma 1 of Carlitz and Moser (1966).
-/

public section

namespace Papers.arxiv_2609_38567

open Polynomial

/-! ### Huxley--Lettington--Schmidt Euclidean single-step reduction -/

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℤ)
    (hF : ∀ i ∈ s, ∀ k, 0 ≤ (F i).coeff k) : ∀ k, 0 ≤ (∏ i ∈ s, F i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => intro k; rw [Finset.prod_empty, coeff_one]; split_ifs <;> linarith
  | insert a s ha ih =>
    intro k; rw [Finset.prod_insert ha, coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hF a (Finset.mem_insert_self a s) p.1)
      (ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) p.2)

private lemma two_set_bij {A S : Finset ℕ} {n : ℕ}
    (hprod : cPoly ℤ A * cPoly ℤ S = consecCPoly ℤ n) :
    (∀ a ∈ A, ∀ s ∈ S, a + s < n) ∧
    (∀ k < n, ∃ a ∈ A, ∃ s ∈ S, a + s = k) ∧
    (∀ a₁ ∈ A, ∀ s₁ ∈ S, ∀ a₂ ∈ A, ∀ s₂ ∈ S, a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂) := by
  have h2 : ∏ j : Fin 2, cPoly ℤ (![A, S] j) = consecCPoly ℤ n := by
    simpa [Fin.prod_univ_two] using hprod
  obtain ⟨hmaps, hinj, hsurj⟩ := prod_cPoly_eq_consecCPoly_iff.mp h2
  refine ⟨fun a ha s hs ↦ ?_, fun k hk ↦ ?_, fun a₁ ha₁ s₁ hs₁ a₂ ha₂ s₂ hs₂ heq ↦ ?_⟩
  · have hm : ∀ j : Fin 2, ![a, s] j ∈ ![A, S] j := by intro j; fin_cases j <;> assumption
    simpa [Fin.sum_univ_two] using hmaps hm
  · obtain ⟨α, hα, hsum⟩ := hsurj hk
    exact ⟨α 0, hα 0, α 1, hα 1, by simpa [Fin.sum_univ_two] using hsum⟩
  · have hm₁ : ∀ j : Fin 2, ![a₁, s₁] j ∈ ![A, S] j := by intro j; fin_cases j <;> assumption
    have hm₂ : ∀ j : Fin 2, ![a₂, s₂] j ∈ ![A, S] j := by intro j; fin_cases j <;> assumption
    have heqF := hinj hm₁ hm₂ (by simpa [Fin.sum_univ_two] using heq)
    exact ⟨by simpa using congrFun heqF 0, by simpa using congrFun heqF 1⟩

private lemma two_set_block_structure {A S : Finset ℕ} {n f : ℕ}
    (hn : 1 ≤ n) (hf : 1 < f) (hprod : cPoly ℤ A * cPoly ℤ S = consecCPoly ℤ n)
    (hrange : ∀ r < f, r ∈ A) (hfA : f ∉ A) :
    ∀ q, q * f < n → (q + 1) * f ≤ n ∧
      (∀ r < f, (q * f + r ∈ A ↔ q * f ∈ A)) ∧ (∀ r < f, r ≠ 0 → q * f + r ∉ S) := by
  obtain ⟨hadd_lt, hex_add, huniq_add⟩ := two_set_bij hprod
  have h0A : 0 ∈ A := hrange 0 (by omega)
  have h0S : 0 ∈ S := by
    obtain ⟨a, _, s, hs, h0⟩ := hex_add 0 (by omega)
    exact (show s = 0 by omega) ▸ hs
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hqf
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨?_, fun r hr ↦ by simp [h0A, hrange r hr], fun r hr hr0 hrS ↦
        hr0 (huniq_add r (hrange r hr) 0 h0S 0 h0A r (by simpa using hrS) (by omega)).1⟩
      have hlt := hadd_lt (f - 1) (hrange (f - 1) (by omega)) 0 h0S; omega
    · have hfn : f < n := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right f hq) hqf
      have hfS : f ∈ S := by
        obtain ⟨a, ha, s, hs, has⟩ := hex_add f hfn
        have hs0 : s ≠ 0 := fun hs0 ↦ hfA ((show a = f by omega) ▸ ha)
        have hge : f ≤ s := by
          by_contra hslt; exact (ih 0 hq (by omega)).2.2 s (by omega) hs0 (by simpa using hs)
        exact (show s = f by omega) ▸ hs
      have hS_lt_dvd : ∀ s ∈ S, s < q * f → s / f < q ∧ (s / f) * f = s := fun s hs hslt ↦ by
        have hdiv_lt : s / f < q := by
          by_contra hge
          have hle : q * f ≤ (s / f) * f := Nat.mul_le_mul_right f (by omega)
          have hdiv_le : (s / f) * f ≤ s := Nat.div_mul_le_self s f; omega
        have hdecomp : (s / f) * f + s % f = s := by simpa [mul_comm] using Nat.div_add_mod s f
        have hs' : (s / f) * f + s % f ∈ S := by rwa [hdecomp]
        have hmod0 : s % f = 0 := by
          by_contra hne0
          exact (ih (s / f) hdiv_lt (by omega)).2.2 (s % f) (Nat.mod_lt s (by omega)) hne0 hs'
        exact ⟨hdiv_lt, by omega⟩
      by_cases hqA : q * f ∈ A
      · have hqf_f_lt : q * f + f < n := hadd_lt (q * f) hqA f hfS
        have hnotS : ∀ r < f, r ≠ 0 → q * f + r ∉ S := fun r hr hr0 hrS ↦ by
          have huniq := huniq_add (f - r) (hrange (f - r) (by omega)) (q * f + r) hrS
            (q * f) hqA f hfS (by omega)
          have : f ≤ q * f := by simpa using Nat.mul_le_mul_right f hq
          omega
        have hq_notS : q * f ∉ S := fun hqS ↦ by
          have huniq := huniq_add (q * f) hqA 0 h0S 0 h0A (q * f) hqS (by omega)
          have : 0 < q * f := Nat.mul_pos hq (by omega); omega
        refine ⟨by rw [Nat.add_mul, Nat.one_mul]; omega,
          fun r hr ↦ ⟨fun _ ↦ hqA, fun _ ↦ ?_⟩, hnotS⟩
        obtain ⟨a₁, ha₁, s₁, hs₁, has₁⟩ := hex_add (q * f + r) (by omega)
        have hs₁_lt : s₁ < q * f := by
          by_contra hs₁_ge
          rcases Nat.eq_zero_or_pos (s₁ - q * f) with hd0 | hdpos
          · exact hq_notS ((show s₁ = q * f by omega) ▸ hs₁)
          · have hseq : q * f + (s₁ - q * f) = s₁ := by omega
            exact hnotS (s₁ - q * f) (by omega) (by omega) (hseq.symm ▸ hs₁)
        obtain ⟨hq₂_lt, hq₂_eq⟩ := hS_lt_dvd s₁ hs₁ hs₁_lt
        rcases Nat.eq_zero_or_pos (s₁ / f) with hq₂0 | hq₂_pos
        · rw [hq₂0, Nat.zero_mul] at hq₂_eq
          exact (show a₁ = q * f + r by omega) ▸ ha₁
        · set q₁ := q - s₁ / f
          have hq₁₂ : q₁ * f + (s₁ / f) * f = q * f := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have ha₁' : q₁ * f + r ∈ A := (show a₁ = q₁ * f + r by omega) ▸ ha₁
          have hq₁A : q₁ * f ∈ A := ((ih q₁ (by omega)
            (lt_of_le_of_lt (Nat.mul_le_mul_right f (by omega)) hqf)).2.1 r hr).mp ha₁'
          have huniq := huniq_add (q₁ * f) hq₁A s₁ hs₁ (q * f) hqA 0 h0S (by omega)
          have : 0 < s₁ := hq₂_eq ▸ Nat.mul_pos hq₂_pos (by omega); omega
      · obtain ⟨a₀, ha₀, s₀, hs₀, has₀⟩ := hex_add (q * f) hqf
        have hs₀_ne : s₀ ≠ 0 := fun hs0 ↦ hqA ((show a₀ = q * f by omega) ▸ ha₀)
        have hexists_split : ∃ q₁ q₂, q₁ < q ∧ 1 ≤ q₂ ∧ q₁ + q₂ = q ∧
            q₁ * f ∈ A ∧ q₂ * f ∈ S := by
          rcases eq_or_lt_of_le (by omega : s₀ ≤ q * f) with rfl | hs₀_lt
          · exact ⟨0, q, hq, hq, Nat.zero_add q, by simpa using h0A, hs₀⟩
          · obtain ⟨hq₂_lt, hq₂_eq⟩ := hS_lt_dvd s₀ hs₀ hs₀_lt
            have hq₂_pos : 1 ≤ s₀ / f := Nat.pos_of_ne_zero fun hz ↦ by
              rw [hz, Nat.zero_mul] at hq₂_eq
              exact hs₀_ne hq₂_eq.symm
            set q₁ := q - s₀ / f
            have hq₁₂ : q₁ * f + (s₀ / f) * f = q * f := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            exact ⟨q₁, s₀ / f, by omega, hq₂_pos, Nat.sub_add_cancel (by omega),
              (show a₀ = q₁ * f by omega) ▸ ha₀, hq₂_eq.symm ▸ hs₀⟩
        obtain ⟨q₁, q₂, hq₁_lt, hq₂_pos, hq₁₂, hq₁A, hq₂S⟩ := hexists_split
        have hq₁_block : ∀ r < f, q₁ * f + r ∈ A := fun r hr ↦
          ((ih q₁ hq₁_lt (lt_of_le_of_lt (Nat.mul_le_mul_right f (by omega)) hqf)).2.1 r hr).mpr
            hq₁A
        have hq₂f_pos : 0 < q₂ * f := Nat.mul_pos hq₂_pos (by omega)
        have hrepr : ∀ r, (q₁ * f + r) + q₂ * f = q * f + r := fun r ↦ by
          calc (q₁ * f + r) + q₂ * f = (q₁ + q₂) * f + r := by ring
            _ = q * f + r := by rw [hq₁₂]
        refine ⟨?_, fun r hr ↦ ⟨fun hrA ↦ ?_, fun h ↦ absurd h hqA⟩, fun r hr hr0 hrS ↦ ?_⟩
        · have hlt := hadd_lt (q₁ * f + (f - 1)) (hq₁_block (f - 1) (by omega)) (q₂ * f) hq₂S
          rw [hrepr (f - 1)] at hlt; rw [Nat.add_mul, Nat.one_mul]; omega
        · have huniq := huniq_add (q * f + r) hrA 0 h0S (q₁ * f + r) (hq₁_block r hr)
            (q₂ * f) hq₂S (by rw [Nat.add_zero, hrepr r])
          omega
        · have huniq := huniq_add 0 h0A (q * f + r) hrS (q₁ * f + r) (hq₁_block r hr)
            (q₂ * f) hq₂S (by rw [Nat.zero_add, hrepr r])
          omega

private lemma two_set_step {A S : Finset ℕ} {n f : ℕ}
    (hn : 1 ≤ n) (hf : 1 < f) (hprod : cPoly ℤ A * cPoly ℤ S = consecCPoly ℤ n)
    (hrange : ∀ r < f, r ∈ A) (hfA : f ∉ A) :
    f ∣ n ∧ (∀ s ∈ S, f ∣ s) ∧ 1 ∉ (A.filter (f ∣ ·)).image (· / f) ∧
      cPoly ℤ A =
        consecCPoly ℤ f * (cPoly ℤ ((A.filter (f ∣ ·)).image (· / f))).comp (X ^ f) := by
  obtain ⟨hadd_lt, hex_add, _⟩ := two_set_bij hprod
  have hblock := two_set_block_structure hn hf hprod hrange hfA
  have h0A : 0 ∈ A := hrange 0 (by omega)
  have h0S : 0 ∈ S := by
    obtain ⟨a, _, s, hs, h0⟩ := hex_add 0 (by omega)
    exact (show s = 0 by omega) ▸ hs
  have hfn_dvd : f ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero]; by_contra hmod
    have hd : (n / f) * f + n % f = n := by simpa [mul_comm] using Nat.div_add_mod n f
    have hmlt : n % f < f := Nat.mod_lt n (by omega)
    have hle := (hblock (n / f) (by omega)).1
    rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hS_dvd : ∀ s ∈ S, f ∣ s := fun s hs ↦ by
    have hslt : s < n := by simpa using hadd_lt 0 h0A s hs
    rw [Nat.dvd_iff_mod_eq_zero]; by_contra hmod
    have hdecomp : (s / f) * f + s % f = s := by simpa [mul_comm] using Nat.div_add_mod s f
    have hs' : (s / f) * f + s % f ∈ S := by rwa [hdecomp]
    exact (hblock (s / f) (lt_of_le_of_lt (Nat.div_mul_le_self s f) hslt)).2.2 (s % f)
      (Nat.mod_lt s (by omega)) hmod hs'
  set A' := (A.filter (f ∣ ·)).image (· / f)
  have h1A' : 1 ∉ A' := by
    simp only [A', Finset.mem_image, Finset.mem_filter]
    rintro ⟨a, ⟨haA, r, rfl⟩, hdiv⟩
    rw [Nat.mul_div_cancel_left r (by omega : 0 < f)] at hdiv
    subst hdiv; exact hfA (by simpa using haA)
  refine ⟨hfn_dvd, hS_dvd, h1A', ?_⟩
  rw [consecCPoly_mul_cPoly_comp_X_pow, cPoly_inj]; ext k
  simp only [A', Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
    Prod.exists]
  refine ⟨fun hkA ↦ ?_, ?_⟩
  · have hklt : k < n := by simpa using hadd_lt k hkA 0 h0S
    have hdecomp : (k / f) * f + k % f = k := by simpa [mul_comm] using Nat.div_add_mod k f
    have hkA' : (k / f) * f + k % f ∈ A := by rwa [hdecomp]
    have hqfA : (k / f) * f ∈ A :=
      ((hblock (k / f) (lt_of_le_of_lt (Nat.div_mul_le_self k f) hklt)).2.1
        (k % f) (Nat.mod_lt k (by omega))).mp hkA'
    exact ⟨k % f, k / f, ⟨Nat.mod_lt k (by omega), ⟨(k / f) * f, ⟨hqfA, ⟨k / f, mul_comm _ _⟩⟩,
      Nat.mul_div_cancel (k / f) (by omega)⟩⟩, (Nat.mod_add_div k f).trans (by ring)⟩
  · rintro ⟨r, q, ⟨hr, ⟨a, ⟨haA, ⟨t, rfl⟩⟩, rfl⟩⟩, rfl⟩
    rw [Nat.mul_div_cancel_left t (by omega : 0 < f)]
    have htfA : t * f ∈ A := by simpa [mul_comm] using haA
    have htflt : t * f < n := by simpa using hadd_lt (t * f) htfA 0 h0S
    simpa [mul_comm, add_comm] using ((hblock t htflt).2.1 r hr).mpr htfA

/-- If every element of `B` is divisible by $f \ge 1$, then $C_B(x) = C_{B / f}(x^f)$. -/
theorem cPoly_eq_comp_X_pow_of_dvd {R : Type*} [CommSemiring R] {B : Finset ℕ} {f : ℕ}
    (hf : 1 ≤ f) (hdvd : ∀ b ∈ B, f ∣ b) :
    cPoly R B = (cPoly R (B.image (· / f))).comp (X ^ f) := by
  rw [cPoly_comp_X_pow _ hf]; congr 1; ext b
  simp only [Finset.mem_image]
  exact ⟨fun hb ↦ ⟨b / f, ⟨b, hb, rfl⟩, Nat.mul_div_cancel' (hdvd b hb)⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxb⟩ ↦ hxb ▸ (Nat.mul_div_cancel' (hdvd x hx)).symm ▸ hx⟩

private lemma cPoly_prod_consecCPoly_step_unique {m n : ℕ} (hn : 1 < n)
    {B : Fin m → Finset ℕ} {j₁ j₂ : Fin m} {f₁ f₂ : ℕ} {B₁ B₂ : Fin m → Finset ℕ}
    (h1_mem_j₁ : 1 ∈ B j₁) (hf₁_min : ∀ r < f₁, r ∈ B j₁) (hf₁_notMem : f₁ ∉ B j₁)
    (hf₁_gt : 1 < f₁)
    (hBj₁_eq : cPoly ℤ (B j₁) = consecCPoly ℤ f₁ * (cPoly ℤ (B₁ j₁)).comp (X ^ f₁))
    (hB₁_ne : ∀ i, i ≠ j₁ → cPoly ℤ (B i) = (cPoly ℤ (B₁ i)).comp (X ^ f₁))
    (hf₂_gt : 1 < f₂) (hf₂_dvd : f₂ ∣ n) (h1_B₂ : 1 ∉ B₂ j₂)
    (hBj₂_eq : cPoly ℤ (B j₂) = consecCPoly ℤ f₂ * (cPoly ℤ (B₂ j₂)).comp (X ^ f₂))
    (hB₂_ne : ∀ i, i ≠ j₂ → cPoly ℤ (B i) = (cPoly ℤ (B₂ i)).comp (X ^ f₂))
    (hB₂_prod : ∏ i, cPoly ℤ (B₂ i) = consecCPoly ℤ (n / f₂)) :
    (j₂, f₂, B₂) = (j₁, f₁, B₁) := by
  have hndiv_pos : 1 ≤ n / f₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hf₂_dvd) (by omega)
  have h0B₂ : ∀ i, 0 ∈ B₂ i := zero_mem_of_prod_cPoly_eq_consecCPoly hndiv_pos hB₂_prod
  have hj_eq : j₂ = j₁ := by
    by_contra hj_ne
    have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff 1) (hB₂_ne j₁ (Ne.symm hj_ne))
    have hnd : ¬ f₂ ∣ 1 := fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
    rw [coeff_cPoly, ite_eq_left_iff.mpr (absurd h1_mem_j₁), ← expand_eq_comp_X_pow,
      coeff_expand (by omega : 0 < f₂), ite_eq_right_iff.mpr (absurd · hnd)] at hc
    omega
  subst hj_eq
  have hf₂_range : ∀ r < f₂, r ∈ B j₂ := fun r hr ↦ by
    have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff r) hBj₂_eq
    rw [consecCPoly_mul_cPoly_comp_X_pow, coeff_cPoly, coeff_cPoly] at hc
    have hm : r ∈ ((Finset.range f₂ ×ˢ B₂ j₂).image fun p ↦ p.1 + f₂ * p.2) :=
      Finset.mem_image.mpr ⟨(r, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr,
        h0B₂ j₂⟩, by simp⟩
    rw [ite_eq_left_iff.mpr (absurd hm)] at hc
    by_contra hrn; rw [ite_eq_right_iff.mpr (absurd · hrn)] at hc; omega
  have hf₂_notMem : f₂ ∉ B j₂ := fun hf₂_in ↦ by
    have hc := congrArg (fun P : Polynomial ℤ ↦ P.coeff f₂) hBj₂_eq
    rw [consecCPoly_mul_cPoly_comp_X_pow, coeff_cPoly, ite_eq_left_iff.mpr (absurd hf₂_in),
      coeff_cPoly] at hc
    have hnot : f₂ ∉ ((Finset.range f₂ ×ˢ B₂ j₂).image fun p ↦ p.1 + f₂ * p.2) := by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
      rintro ⟨r, q, ⟨hr, hq⟩, heq⟩
      have hq1 : q = 1 := by
        rcases q with _ | _ | q
        · omega
        · rfl
        · have : f₂ * (q + 1 + 1) = f₂ * q + 2 * f₂ := by ring
          omega
      subst hq1; exact h1_B₂ hq
    rw [ite_eq_right_iff.mpr (absurd · hnot)] at hc; omega
  have hf_eq : f₂ = f₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hf₂_notMem (hf₁_min f₂ hlt)
    · exact hf₁_notMem (hf₂_range f₁ hgt)
  subst hf_eq
  have hB_eq : B₂ = B₁ := by
    funext i; by_cases hi : i = j₂
    · subst hi
      have hmul_eq : consecCPoly ℤ f₂ * expand ℤ f₂ (cPoly ℤ (B₂ i)) =
          consecCPoly ℤ f₂ * expand ℤ f₂ (cPoly ℤ (B₁ i)) := by
        rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, ← hBj₂_eq, ← hBj₁_eq]
      have hne0 : consecCPoly ℤ f₂ ≠ 0 := consecCPoly_eq_zero_iff.not.mpr (by omega)
      exact cPoly_injective ℤ (expand_injective (by omega : 0 < f₂) (mul_left_cancel₀ hne0 hmul_eq))
    · have hexp_eq : expand ℤ f₂ (cPoly ℤ (B₂ i)) = expand ℤ f₂ (cPoly ℤ (B₁ i)) := by
        rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, ← hB₂_ne i hi, ← hB₁_ne i hi]
      exact cPoly_injective ℤ (expand_injective (by omega : 0 < f₂) hexp_eq)
  subst hB_eq; rfl

/-- Huxley--Lettington--Schmidt Euclidean single-step reduction: for any $n > 1$ and any indexed
family `B : Fin m → Finset ℕ` satisfying $\prod_i C_{B_i}(x) = C_{\langle n \rangle}(x)$ in
$\mathbb{Z}[x]$, there exist a unique index $j_1$, a unique divisor $f_1 > 1$ of $n$, and a unique
reduced family $\tilde B : \mathrm{Fin}\,m \to \mathrm{Finset}\,\mathbb{N}$ such that
$1 \notin \tilde B_{j_1}$,
$C_{B_{j_1}}(x) = C_{\langle f_1 \rangle}(x) C_{\tilde B_{j_1}}(x^{f_1})$,
$C_{B_i}(x) = C_{\tilde B_i}(x^{f_1})$ for all $i \neq j_1$, and
$\prod_i C_{\tilde B_i}(x) = C_{\langle n / f_1 \rangle}(x)$. -/
theorem cPoly_prod_consecCPoly_step {m n : ℕ} (hn : 1 < n) {B : Fin m → Finset ℕ}
    (hprod : ∏ i, cPoly ℤ (B i) = consecCPoly ℤ n) :
    ∃! p : Fin m × ℕ × (Fin m → Finset ℕ),
      1 < p.2.1 ∧ p.2.1 ∣ n ∧ 1 ∉ p.2.2 p.1 ∧
      cPoly ℤ (B p.1) = consecCPoly ℤ p.2.1 * (cPoly ℤ (p.2.2 p.1)).comp (X ^ p.2.1) ∧
      (∀ i, i ≠ p.1 → cPoly ℤ (B i) = (cPoly ℤ (p.2.2 i)).comp (X ^ p.2.1)) ∧
      ∏ i, cPoly ℤ (p.2.2 i) = consecCPoly ℤ (n / p.2.1) := by
  have h0B : ∀ i, 0 ∈ B i := zero_mem_of_prod_cPoly_eq_consecCPoly (by omega) hprod
  obtain ⟨α₁, hα₁_mem, hα₁_sum⟩ := (prod_cPoly_eq_consecCPoly_iff.mp hprod).2.2 hn
  obtain ⟨j₁, hj₁_one⟩ : ∃ j₁, α₁ j₁ = 1 := by
    by_contra hall; push Not at hall
    rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun i : Fin m ↦ α₁ i ≠ 0) with he | hne
    · have h0 : ∑ i, α₁ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        by_contra hi
        exact Finset.notMem_empty i (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      dsimp only at hα₁_sum; omega
    · obtain ⟨i₀, hi₀⟩ := hne; rw [Finset.mem_filter] at hi₀
      have hi₀_ge : 2 ≤ α₁ i₀ := by have := hall i₀; omega
      have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (α₁ i)) (Finset.mem_univ i₀)
      dsimp only at hα₁_sum; omega
  have h1_mem_j₁ : 1 ∈ B j₁ := hj₁_one ▸ hα₁_mem j₁
  have hexists_notMem : ∃ k, k ∉ B j₁ := ⟨(B j₁).sup id + 1, fun hk ↦ by
    have hle := Finset.le_sup (f := id) hk; dsimp only [id] at hle; omega⟩
  classical
  let f₁ : ℕ := Nat.find hexists_notMem
  have hf₁_notMem : f₁ ∉ B j₁ := Nat.find_spec hexists_notMem
  have hf₁_min : ∀ r < f₁, r ∈ B j₁ := fun r hr ↦ by
    by_contra hrn; exact Nat.find_min hexists_notMem hr hrn
  have hf₁_gt_one : 1 < f₁ := by
    by_contra hle
    rcases (show f₁ = 0 ∨ f₁ = 1 by omega) with h0 | h1
    · exact hf₁_notMem (h0 ▸ h0B j₁)
    · exact hf₁_notMem (h1 ▸ h1_mem_j₁)
  let Q : Polynomial ℤ := ∏ i ∈ Finset.univ.erase j₁, cPoly ℤ (B i)
  have hmul_Q : cPoly ℤ (B j₁) * Q = consecCPoly ℤ n := by
    rw [← hprod]
    exact Finset.mul_prod_erase Finset.univ (fun i ↦ cPoly ℤ (B i)) (Finset.mem_univ j₁)
  have hQ_cpoly : IsCPoly Q :=
    isCPoly_of_mul_isCPoly_left (hmul_Q.symm ▸ isCPoly_consecCPoly n) (isCPoly_cPoly (B j₁))
      (cPoly_eq_zero_iff.not.mpr (Finset.nonempty_iff_ne_empty.mp ⟨0, h0B j₁⟩))
      (coeff_prod_nonneg _ _ fun i _ ↦ (isCPoly_cPoly (B i)).coeff_nonneg)
  let S : Finset ℕ := Q.support
  obtain ⟨hf₁_dvd_n, hS_dvd, h1_notMem, hBj₁_eq⟩ :=
    two_set_step (by omega) hf₁_gt_one (hQ_cpoly.cPoly_support.symm ▸ hmul_Q) hf₁_min hf₁_notMem
  have hBi_sub_S : ∀ i, i ≠ j₁ → B i ⊆ S := fun i hi b hb ↦ by
    have hi_er : i ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    let R_rest : Polynomial ℤ := ∏ k ∈ (Finset.univ.erase j₁).erase i, cPoly ℤ (B k)
    have hQ_split : Q = cPoly ℤ (B i) * R_rest :=
      (Finset.mul_prod_erase (Finset.univ.erase j₁) (fun k ↦ cPoly ℤ (B k)) hi_er).symm
    have hR_0 : R_rest.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_prod]
      exact Finset.prod_eq_one fun k _ ↦ by
        rw [eval_zero_cPoly, ite_eq_left_iff.mpr (absurd (h0B k))]
    have hR_nn : ∀ k, 0 ≤ R_rest.coeff k :=
      coeff_prod_nonneg _ _ fun k _ ↦ (isCPoly_cPoly (B k)).coeff_nonneg
    have hge : 1 ≤ Q.coeff b := by
      rw [hQ_split, coeff_mul]
      have hm : (b, 0) ∈ Finset.antidiagonal b := Finset.mem_antidiagonal.mpr (Nat.add_zero b)
      have hsingle := Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦ (cPoly ℤ (B i)).coeff p.1 * R_rest.coeff p.2)
        (fun p _ ↦ mul_nonneg ((isCPoly_cPoly (B i)).coeff_nonneg p.1) (hR_nn p.2)) hm
      dsimp only at hsingle
      rw [coeff_cPoly, ite_eq_left_iff.mpr (absurd hb), hR_0, mul_one] at hsingle
      exact hsingle
    exact mem_support_iff.mpr (by linarith)
  let B' : Fin m → Finset ℕ := fun i ↦
    if i = j₁ then ((B j₁).filter (f₁ ∣ ·)).image (· / f₁) else (B i).image (· / f₁)
  have hB'_j₁ : B' j₁ = ((B j₁).filter (f₁ ∣ ·)).image (· / f₁) := by simp [B']
  have hB'_ne : ∀ i, i ≠ j₁ → cPoly ℤ (B i) = (cPoly ℤ (B' i)).comp (X ^ f₁) := fun i hi ↦ by
    dsimp only [B']; rw [ite_eq_right_iff.mpr (absurd · hi)]
    exact cPoly_eq_comp_X_pow_of_dvd (by omega) fun b hb ↦ hS_dvd b (hBi_sub_S i hi hb)
  have hBj₁_B' : cPoly ℤ (B j₁) = consecCPoly ℤ f₁ * (cPoly ℤ (B' j₁)).comp (X ^ f₁) := by
    rwa [hB'_j₁]
  have hB'_prod : ∏ i, cPoly ℤ (B' i) = consecCPoly ℤ (n / f₁) := by
    have hprod_expand : consecCPoly ℤ f₁ * expand ℤ f₁ (∏ i, cPoly ℤ (B' i)) =
        consecCPoly ℤ f₁ * expand ℤ f₁ (consecCPoly ℤ (n / f₁)) := by
      rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁), ← mul_assoc]
      have hj₁_exp : consecCPoly ℤ f₁ * expand ℤ f₁ (cPoly ℤ (B' j₁)) = cPoly ℤ (B j₁) := by
        rw [expand_eq_comp_X_pow, ← hBj₁_B']
      have her_exp : ∏ i ∈ Finset.univ.erase j₁, expand ℤ f₁ (cPoly ℤ (B' i)) =
          ∏ i ∈ Finset.univ.erase j₁, cPoly ℤ (B i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [expand_eq_comp_X_pow, ← hB'_ne i (Finset.mem_erase.mp hi).1]
      rw [hj₁_exp, her_exp,
        Finset.mul_prod_erase Finset.univ (fun i ↦ cPoly ℤ (B i)) (Finset.mem_univ j₁), hprod]
      conv_lhs => rw [← Nat.mul_div_cancel' hf₁_dvd_n]
      rw [consecCPoly_mul, expand_eq_comp_X_pow]
    have hne0 : consecCPoly ℤ f₁ ≠ 0 := consecCPoly_eq_zero_iff.not.mpr (by omega)
    exact expand_injective (by omega : 0 < f₁) (mul_left_cancel₀ hne0 hprod_expand)
  refine ⟨(j₁, f₁, B'), ⟨hf₁_gt_one, hf₁_dvd_n, by dsimp only; rwa [hB'_j₁], hBj₁_B', hB'_ne,
    hB'_prod⟩, ?_⟩
  rintro ⟨j₂, f₂, B₂⟩ ⟨hf₂_gt, hf₂_dvd, h1_B₂, hBj₂_eq, hB₂_ne, hB₂_prod⟩
  exact cPoly_prod_consecCPoly_step_unique hn h1_mem_j₁ hf₁_min hf₁_notMem hf₁_gt_one
    hBj₁_B' hB'_ne hf₂_gt hf₂_dvd h1_B₂ hBj₂_eq hB₂_ne hB₂_prod

/-! ### Characterisation of $c$-irreducibility of $C_{\langle f \rangle}(x^a)$ and $a = 0$
erratum -/

/-- Over $\mathbb{Z}[x]$, $C_{\langle f \rangle}(x)$ is $c$-irreducible if and only if $f$ is
prime. -/
@[simp]
theorem isCIrreducible_consecCPoly_iff {f : ℕ} :
    IsCIrreducible (consecCPoly ℤ f) ↔ Nat.Prime f := by
  rw [isCIrreducible_iff_not_exists_mul]
  constructor
  · rintro ⟨hnt, hno⟩
    have hf : 1 < f := isNontrivialCPoly_consecCPoly_iff.mp hnt
    by_contra hnp
    obtain ⟨f₁, hf₁_dvd, hf₁_ne1, hf₁_nef⟩ := Nat.exists_dvd_of_not_prime hf hnp
    obtain ⟨f₂, rfl⟩ := hf₁_dvd
    have hf₁_gt : 1 < f₁ := by
      have hf₁_pos : 0 < f₁ := Nat.pos_of_ne_zero fun h0 : f₁ = 0 ↦ by subst h0; simp at hf
      omega
    have hf₂_gt : 1 < f₂ := by
      by_contra hle
      rcases (show f₂ = 0 ∨ f₂ = 1 by omega) with rfl | rfl
      · simp at hf
      · exact hf₁_nef (Nat.mul_one f₁).symm
    exact hno ⟨consecCPoly ℤ f₁, (consecCPoly ℤ f₂).comp (X ^ f₁),
      isNontrivialCPoly_consecCPoly_iff.mpr hf₁_gt,
      (isNontrivialCPoly_consecCPoly_comp_X_pow_iff (by omega)).mpr hf₂_gt, consecCPoly_mul f₁ f₂⟩
  · intro hprime
    refine ⟨isNontrivialCPoly_consecCPoly_iff.mpr hprime.one_lt, ?_⟩
    rintro ⟨P, Q, hP, hQ, hPQ⟩
    let B : Fin 2 → Finset ℕ := ![P.support, Q.support]
    have hB0 : cPoly ℤ (B 0) = P := hP.isCPoly.cPoly_support
    have hB1 : cPoly ℤ (B 1) = Q := hQ.isCPoly.cPoly_support
    have hprod : ∏ i : Fin 2, cPoly ℤ (B i) = consecCPoly ℤ f := by
      rw [Fin.prod_univ_two, hB0, hB1, hPQ]
    obtain ⟨⟨j₁, f₁, B'⟩, hstep, _⟩ := cPoly_prod_consecCPoly_step hprime.one_lt hprod
    dsimp only at hstep
    rcases hstep with ⟨hf₁_gt, hf₁_dvd, _, _, hB'_ne, hB'_prod⟩
    have hf₁_eq : f₁ = f := (hprime.eq_one_or_self_of_dvd f₁ hf₁_dvd).resolve_left (by omega)
    subst hf₁_eq
    rw [Nat.div_self hprime.pos, consecCPoly_one, prod_cPoly_eq_one_iff] at hB'_prod
    fin_cases j₁
    · have h1 := hB'_ne 1 (by decide)
      rw [hB1, hB'_prod 1, cPoly_singleton_zero, one_comp] at h1; exact hQ.ne_one h1
    · have h0 := hB'_ne 0 (by decide)
      rw [hB0, hB'_prod 0, cPoly_singleton_zero, one_comp] at h0; exact hP.ne_one h0

private lemma dvd_support_of_mul_eq_comp_X_pow {P A B : Polynomial ℤ} {a : ℕ}
    (ha : 1 ≤ a) (hA : IsCPoly A) (hB : IsCPoly B) (hB0 : 0 ∈ B.support)
    (hAB : P.comp (X ^ a) = A * B) : ∀ k ∈ A.support, a ∣ k := fun k hk ↦ by
  by_contra hndvd
  have hc := congrArg (fun Q : Polynomial ℤ ↦ Q.coeff k) hAB
  rw [← expand_eq_comp_X_pow, coeff_expand (by omega : 0 < a),
    ite_eq_right_iff.mpr (absurd · hndvd), coeff_mul] at hc
  have hA_k : A.coeff k = 1 :=
    (isCPoly_iff_forall_coeff.mp hA k).resolve_left (mem_support_iff.mp hk)
  have hB_0 : B.coeff 0 = 1 :=
    (isCPoly_iff_forall_coeff.mp hB 0).resolve_left (mem_support_iff.mp hB0)
  have hm : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (Nat.add_zero k)
  have hge := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ A.coeff p.1 * B.coeff p.2)
    (fun p _ ↦ mul_nonneg (hA.coeff_nonneg p.1) (hB.coeff_nonneg p.2)) hm
  dsimp only at hge; rw [hA_k, hB_0, mul_one] at hge; linarith

/-- For any polynomial $P \in \mathbb{Z}[x]$ with constant term $P(0) = 1$ and any $a \ge 1$,
$P(x^a)$ is $c$-irreducible if and only if $P(x)$ is $c$-irreducible. -/
theorem isCIrreducible_comp_X_pow_iff_of_eval_zero_eq_one {P : Polynomial ℤ}
    (hP0 : P.eval 0 = 1) {a : ℕ} (ha : 1 ≤ a) :
    IsCIrreducible (P.comp (X ^ a)) ↔ IsCIrreducible P := by
  have hexp_inj := expand_injective (R := ℤ) (by omega : 0 < a)
  have hnt_iff : IsNontrivialCPoly (P.comp (X ^ a)) ↔ IsNontrivialCPoly P := by
    rw [isNontrivialCPoly_def, isNontrivialCPoly_def]
    refine ⟨fun ⟨hc, h0, h1⟩ ↦ ⟨isCPoly_iff_forall_coeff.mpr fun k ↦ ?_,
      fun hp ↦ h0 (by simp [hp]), fun hp ↦ h1 (by simp [hp])⟩,
      fun ⟨hc, h0, h1⟩ ↦ ⟨hc.comp_X_pow ha, ?_, ?_⟩⟩
    · have hk := isCPoly_iff_forall_coeff.mp hc (k * a)
      rwa [← expand_eq_comp_X_pow, coeff_expand_mul (by omega : 0 < a)] at hk
    · rw [← expand_eq_comp_X_pow, expand_ne_zero (by omega)]; exact h0
    · exact fun h ↦ h1 (hexp_inj (by rw [expand_eq_comp_X_pow, h, map_one]))
  rw [isCIrreducible_iff_not_exists_mul, isCIrreducible_iff_not_exists_mul, hnt_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨A, B, hA, hB, hAB⟩
    have hAB0 : A.eval 0 * B.eval 0 = 1 := by
      rw [← eval_mul, ← hAB, eval_comp, eval_pow, eval_X, zero_pow (by omega), hP0]
    have hA0 : 0 ∈ A.support := by
      rcases hA.isCPoly.eval_zero_eq_zero_or_one with h0 | h1
      · rw [h0, zero_mul] at hAB0; omega
      · rw [← coeff_zero_eq_eval_zero] at h1; exact mem_support_iff.mpr (by linarith)
    have hB0 : 0 ∈ B.support := by
      rcases hB.isCPoly.eval_zero_eq_zero_or_one with h0 | h1
      · rw [h0, mul_zero] at hAB0; omega
      · rw [← coeff_zero_eq_eval_zero] at h1; exact mem_support_iff.mpr (by linarith)
    let A' := cPoly ℤ (A.support.image (· / a)); let B' := cPoly ℤ (B.support.image (· / a))
    have hA_eq : A = A'.comp (X ^ a) := hA.isCPoly.cPoly_support ▸ cPoly_eq_comp_X_pow_of_dvd ha
      (dvd_support_of_mul_eq_comp_X_pow ha hA.isCPoly hB.isCPoly hB0 hAB)
    have hB_eq : B = B'.comp (X ^ a) := hB.isCPoly.cPoly_support ▸ cPoly_eq_comp_X_pow_of_dvd ha
      (dvd_support_of_mul_eq_comp_X_pow ha hB.isCPoly hA.isCPoly hA0 (mul_comm A B ▸ hAB))
    have hP_eq : P = A' * B' := hexp_inj (by
      rw [map_mul, expand_eq_comp_X_pow, expand_eq_comp_X_pow, expand_eq_comp_X_pow,
        ← hA_eq, ← hB_eq, hAB])
    exact ⟨A', B',
      IsNontrivialCPoly.mk (isCPoly_cPoly _) (fun h0 ↦ hA.ne_zero (by simp [hA_eq, h0]))
        (fun h1 ↦ hA.ne_one (by simp [hA_eq, h1])),
      IsNontrivialCPoly.mk (isCPoly_cPoly _) (fun h0 ↦ hB.ne_zero (by simp [hB_eq, h0]))
        (fun h1 ↦ hB.ne_one (by simp [hB_eq, h1])), hP_eq⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨A.comp (X ^ a), B.comp (X ^ a),
      IsNontrivialCPoly.mk (hA.isCPoly.comp_X_pow ha) ?_
        (fun h1 ↦ hA.ne_one (hexp_inj (by rw [expand_eq_comp_X_pow, h1, map_one]))),
      IsNontrivialCPoly.mk (hB.isCPoly.comp_X_pow ha) ?_
        (fun h1 ↦ hB.ne_one (hexp_inj (by rw [expand_eq_comp_X_pow, h1, map_one]))), ?_⟩
    · rw [← expand_eq_comp_X_pow, expand_ne_zero (by omega)]; exact hA.ne_zero
    · rw [← expand_eq_comp_X_pow, expand_ne_zero (by omega)]; exact hB.ne_zero
    · rw [← expand_eq_comp_X_pow, map_mul, expand_eq_comp_X_pow, expand_eq_comp_X_pow]

/-- Characterisation of $c$-irreducibility of $C_{\langle f \rangle}(x^a)$ for $f > 1$ and
$a \ge 1$: $C_{\langle f \rangle}(x^a) \in \mathbb{Z}[x]$ is $c$-irreducible if and only if $f$ is
prime. -/
theorem isCIrreducible_consecCPoly_comp_X_pow_iff_of_one_lt {f a : ℕ} (hf : 1 < f) (ha : 1 ≤ a) :
    IsCIrreducible ((consecCPoly ℤ f).comp (X ^ a)) ↔ Nat.Prime f := by
  rw [isCIrreducible_comp_X_pow_iff_of_eval_zero_eq_one (eval_zero_consecCPoly hf.le) ha,
    isCIrreducible_consecCPoly_iff]

/-- Repaired characterisation of $c$-irreducibility of $C_{\langle f \rangle}(x^a)$: for any
positive exponent $a \ge 1$ and any $f \in \mathbb{N}$, $C_{\langle f \rangle}(x^a) \in
\mathbb{Z}[x]$ is $c$-irreducible if and only if $f$ is prime. -/
theorem isCIrreducible_consecCPoly_comp_X_pow_iff {f a : ℕ} (ha : 1 ≤ a) :
    IsCIrreducible ((consecCPoly ℤ f).comp (X ^ a)) ↔ Nat.Prime f := by
  rcases (show f = 0 ∨ f = 1 ∨ 1 < f by omega) with rfl | rfl | hf
  · simp [Nat.not_prime_zero]
  · simp [Nat.not_prime_one]
  · exact isCIrreducible_consecCPoly_comp_X_pow_iff_of_one_lt hf ha

/-- At $a = 0$ and $f > 1$, $C_{\langle f \rangle}(x^0) = f \in \mathbb{Z}[x]$ is not a
$c$-polynomial. -/
theorem not_isCPoly_consecCPoly_comp_X_pow_zero {f : ℕ} (hf : 1 < f) :
    ¬ IsCPoly ((consecCPoly ℤ f).comp (X ^ 0)) := by
  rw [consecCPoly_comp_X_pow_zero, isCPoly_iff_forall_coeff]
  intro h; have h0 := h 0; rw [coeff_natCast_ite, ite_eq_left_iff.mpr (absurd rfl)] at h0; omega

/-- At $a = 0$ and $f > 1$, $C_{\langle f \rangle}(x^0)$ is not $c$-irreducible. -/
theorem not_isCIrreducible_consecCPoly_comp_X_pow_zero {f : ℕ} (hf : 1 < f) :
    ¬ IsCIrreducible ((consecCPoly ℤ f).comp (X ^ 0)) :=
  fun h ↦ not_isCPoly_consecCPoly_comp_X_pow_zero hf h.isCPoly

/-- Concrete witness at $f = 2$, $a = 0$ showing that $f = 2$ is prime with $f > 1$, yet
$C_{\langle 2 \rangle}(x^0) = 2 \in \mathbb{Z}[x]$ is not $c$-irreducible. -/
theorem lemma2_counterexample_at_zero :
    Nat.Prime 2 ∧ 1 < 2 ∧ ¬ IsCIrreducible ((consecCPoly ℤ 2).comp (X ^ 0)) :=
  ⟨Nat.prime_two, by decide, not_isCIrreducible_consecCPoly_comp_X_pow_zero (by decide)⟩

/-- At $a = 0$ and $f > 1$, $C_{\langle f \rangle}(x^0) = f \in \mathbb{Z}[x]$ cannot be written as
the product of any list of $c$-polynomials. -/
theorem not_exists_cPoly_prod_eq_consecCPoly_comp_X_pow_zero {f : ℕ} (hf : 1 < f) :
    ¬ ∃ fs : List (Polynomial ℤ), (∀ Q ∈ fs, IsCPoly Q) ∧
        fs.prod = (consecCPoly ℤ f).comp (X ^ 0) := by
  rintro ⟨fs, hfs, hprod⟩
  have hev0 : ∀ gs : List (Polynomial ℤ), (∀ Q ∈ gs, IsCPoly Q) →
      gs.prod.eval 0 = 0 ∨ gs.prod.eval 0 = 1 := fun gs ↦ by
    induction gs with
    | nil => intro _; simp
    | cons Q gs ih =>
      intro hgs; rw [List.prod_cons, eval_mul]
      rcases (hgs Q List.mem_cons_self).eval_zero_eq_zero_or_one with hQ0 | hQ1 <;>
        rcases ih (fun R hR ↦ hgs R (List.mem_cons_of_mem Q hR)) with hgs0 | hgs1 <;> simp_all
  have hev := congrArg (eval 0) hprod; rw [consecCPoly_comp_X_pow_zero, eval_natCast] at hev
  rcases hev0 fs hfs with h0 | h1 <;> omega

/-! ### Contrast between $\mathbb{Z}[x]$ and $\mathbb{Z}_2[x]$ for $1 + x^2$ -/

lemma one_add_X_sq_eq_consecCPoly_comp (R : Type*) [CommSemiring R] :
    (1 + X ^ 2 : Polynomial R) = (consecCPoly R 2).comp (X ^ 2) := by
  rw [consecCPoly_two]; simp

/-- In $\mathbb{Z}[x]$, the polynomial $1 + x^2 = C_{\langle 2 \rangle}(x^2)$ is
$c$-irreducible. -/
theorem isCIrreducible_one_add_X_sq_int : IsCIrreducible (1 + X ^ 2 : Polynomial ℤ) := by
  rw [one_add_X_sq_eq_consecCPoly_comp]
  exact (isCIrreducible_consecCPoly_comp_X_pow_iff (by decide)).mpr Nat.prime_two

/-- In $\mathbb{Z}[x]$, the polynomial $1 + x^2$ is irreducible in the ring-theoretic sense. -/
theorem irreducible_one_add_X_sq_int : Irreducible (1 + X ^ 2 : Polynomial ℤ) := by
  have hdeg : (1 + X ^ 2 : Polynomial ℤ).natDegree = 2 := by
    rw [add_comm, ← C_1]; exact natDegree_X_pow_add_C
  have hlc : (1 + X ^ 2 : Polynomial ℤ).leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg, coeff_add, coeff_one, coeff_X_pow]; simp
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  have hp0 : p ≠ 0 := fun hp ↦ by
    have := congrArg (·.coeff 0) (hp ▸ hpq); simp [coeff_X_pow] at this
  have hq0 : q ≠ 0 := fun hq ↦ by
    have := congrArg (·.coeff 0) (hq ▸ hpq); simp [coeff_X_pow] at this
  have hdeg_sum : p.natDegree + q.natDegree = 2 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by rw [← leadingCoeff_mul, ← hpq, hlc]
  rcases (show p.natDegree = 0 ∨ q.natDegree = 0 ∨ (p.natDegree = 1 ∧ q.natDegree = 1) by omega)
    with hp_deg | hq_deg | ⟨hp_deg, _⟩
  · left; rw [eq_C_of_natDegree_eq_zero hp_deg]; rw [leadingCoeff, hp_deg] at hlc_mul
    exact IsUnit.map C (.of_mul_eq_one q.leadingCoeff hlc_mul)
  · right; rw [eq_C_of_natDegree_eq_zero hq_deg]; rw [mul_comm, leadingCoeff, hq_deg] at hlc_mul
    exact IsUnit.map C (.of_mul_eq_one p.leadingCoeff hlc_mul)
  · exfalso
    have hp_eq := eq_X_add_C_of_natDegree_le_one hp_deg.le
    have hp1_unit : p.coeff 1 = 1 ∨ p.coeff 1 = -1 :=
      Int.isUnit_iff.mp (hp_deg ▸ (.of_mul_eq_one q.leadingCoeff hlc_mul : IsUnit p.leadingCoeff))
    let r : ℤ := -p.coeff 0 * p.coeff 1
    have hp_root : p.eval r = 0 := by
      rw [hp_eq]; simp only [eval_add, eval_mul, eval_C, eval_X, r]
      rcases hp1_unit with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> ring
    have hev := congrArg (eval r) hpq
    rw [eval_mul, hp_root, zero_mul, eval_add, eval_one, eval_pow, eval_X] at hev
    linarith [sq_nonneg r]

/-- Over $\mathbb{Z}_2 = \mathbb{Z}/2\mathbb{Z}$, $1 + x^2 = (1 + x)^2$. -/
theorem one_add_X_sq_zmod2_eq_mul :
    (1 + X ^ 2 : Polynomial (ZMod 2)) = (1 + X) * (1 + X) := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  calc (1 + X ^ 2 : Polynomial (ZMod 2)) = 1 + 2 * X + X ^ 2 := by rw [h2, zero_mul, add_zero]
    _ = (1 + X) * (1 + X) := by ring

/-- Over $\mathbb{Z}_2$, $[1 + x, 1 + x]$ is a two-factor $c$-factorisation of $1 + x^2$. -/
theorem isCFactorisation_one_add_X_sq_zmod2 :
    IsCFactorisation (1 + X ^ 2 : Polynomial (ZMod 2)) [1 + X, 1 + X] := by
  have h1X_nt : IsNontrivialCPoly (1 + X : Polynomial (ZMod 2)) := by
    rw [← consecCPoly_two (ZMod 2), isNontrivialCPoly_consecCPoly_iff]; decide
  rw [isCFactorisation_def]; refine ⟨?_, fun Q hQ ↦ ?_, by simp [one_add_X_sq_zmod2_eq_mul]⟩
  · rw [one_add_X_sq_eq_consecCPoly_comp]; exact isCPoly_consecCPoly_comp_X_pow 2 (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;> exact h1X_nt

/-- Over $\mathbb{Z}_2$, $1 + x^2$ is not $c$-irreducible. -/
theorem not_isCIrreducible_one_add_X_sq_zmod2 :
    ¬ IsCIrreducible (1 + X ^ 2 : Polynomial (ZMod 2)) :=
  fun h ↦ h.not_exists_isCFactorisation ⟨[1 + X, 1 + X], by simp,
    isCFactorisation_one_add_X_sq_zmod2⟩

/-- Over $\mathbb{Z}_2$, $1 + x^2$ is reducible in the ring-theoretic sense. -/
theorem not_irreducible_one_add_X_sq_zmod2 :
    ¬ Irreducible (1 + X ^ 2 : Polynomial (ZMod 2)) := by
  intro h
  have h1X_not_unit : ¬ IsUnit (1 + X : Polynomial (ZMod 2)) := fun hu ↦ by
    have hev : (1 + X : Polynomial (ZMod 2)).eval 1 = 0 := by
      simp only [eval_add, eval_one, eval_X]; decide
    simpa [hev] using hu.map (evalRingHom 1)
  rcases h.isUnit_or_isUnit one_add_X_sq_zmod2_eq_mul with hu | hu <;> exact h1X_not_unit hu

/-! ### Explicit counterexamples to Carlitz--Moser Lemma 1 at $n = 12$ and $n = 24$ -/

/-- Explicit factorisation $C_{\langle 12 \rangle}(x) = (1 + x + x^6 + x^7)(1 + x^2 + x^4)$ in
$\mathbb{Z}[x]$. -/
theorem consecCPoly_twelve_eq_mul :
    consecCPoly ℤ 12 = (1 + X + X ^ 6 + X ^ 7) * (1 + X ^ 2 + X ^ 4) := by
  rw [consecCPoly_eq_sum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma cm_factor_one_add_X_add_X6_add_X7 :
    IsNontrivialCPoly (1 + X + X ^ 6 + X ^ 7 : Polynomial ℤ) ∧
      ∀ r a, (1 + X + X ^ 6 + X ^ 7 : Polynomial ℤ) ≠ (consecCPoly ℤ r).comp (X ^ a) := by
  have hA : (1 + X + X ^ 6 + X ^ 7 : Polynomial ℤ) = cPoly ℤ {0, 1, 6, 7} := by
    simp [cPoly_def]; ring
  refine ⟨by rw [hA, isNontrivialCPoly_cPoly_iff]; exact ⟨⟨0, by decide⟩, by decide⟩,
    fun r a hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hc1 := congrArg (·.coeff 1) hr
    rw [hA, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), consecCPoly_comp_X_pow_zero,
      coeff_natCast_ite, ite_eq_right_iff.mpr (absurd · (by decide))] at hc1; omega
  · have hc1 := congrArg (·.coeff 1) hr
    rw [hA, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), ← expand_eq_comp_X_pow,
      coeff_expand ha] at hc1
    obtain rfl : a = 1 := Nat.dvd_one.mp (by
      by_contra hnd; rw [ite_eq_right_iff.mpr (absurd · hnd)] at hc1; omega)
    rw [← expand_eq_comp_X_pow, expand_one] at hr
    have hc7 := congrArg (·.coeff 7) hr; have hc2 := congrArg (·.coeff 2) hr
    rw [hA, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), coeff_consecCPoly] at hc7
    rw [hA, coeff_cPoly, ite_eq_right_iff.mpr (absurd · (by decide)), coeff_consecCPoly] at hc2
    split_ifs at hc7 hc2 <;> omega

/-- Counterexample at $n = 12$ refuting Lemma 1 of Carlitz and Moser (1966): there exist two
non-trivial $c$-polynomials $A, B \in \mathbb{Z}[x]$ with $C_{\langle 12 \rangle} = A B$ such that
neither $A$ nor $B$ has the form $C_{\langle r \rangle}$ for any $r \in \mathbb{N}$ (and in
particular for any divisor $r \mid 12$). -/
theorem carlitzMoser_lemma1_counterexample_twelve :
    ∃ A B : Polynomial ℤ, IsNontrivialCPoly A ∧ IsNontrivialCPoly B ∧
      consecCPoly ℤ 12 = A * B ∧
      (∀ r, A ≠ consecCPoly ℤ r) ∧ (∀ r, B ≠ consecCPoly ℤ r) ∧
      (∀ r, r ∣ 12 → A ≠ consecCPoly ℤ r) ∧ (∀ r, r ∣ 12 → B ≠ consecCPoly ℤ r) := by
  obtain ⟨hA_nt, hA_ne⟩ := cm_factor_one_add_X_add_X6_add_X7
  let B : Polynomial ℤ := 1 + X ^ 2 + X ^ 4
  have hB : B = cPoly ℤ {0, 2, 4} := by simp [B, cPoly_def]; ring
  have hB_nt : IsNontrivialCPoly B := by
    rw [hB, isNontrivialCPoly_cPoly_iff]; exact ⟨⟨0, by decide⟩, by decide⟩
  have hA_ne1 : ∀ r, (1 + X + X ^ 6 + X ^ 7 : Polynomial ℤ) ≠ consecCPoly ℤ r :=
    fun r hr ↦ hA_ne r 1 (by simpa [← expand_eq_comp_X_pow] using hr)
  have hB_ne1 : ∀ r, B ≠ consecCPoly ℤ r := fun r hr ↦ by
    have hc2 := congrArg (·.coeff 2) hr; have hc1 := congrArg (·.coeff 1) hr
    rw [hB, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), coeff_consecCPoly] at hc2
    rw [hB, coeff_cPoly, ite_eq_right_iff.mpr (absurd · (by decide)), coeff_consecCPoly] at hc1
    split_ifs at hc2 hc1 <;> omega
  exact ⟨1 + X + X ^ 6 + X ^ 7, B, hA_nt, hB_nt, consecCPoly_twelve_eq_mul,
    hA_ne1, hB_ne1, fun r _ ↦ hA_ne1 r, fun r _ ↦ hB_ne1 r⟩

/-- Explicit factorisation $C_{\langle 24 \rangle}(x) =
(1 + x + x^6 + x^7)(1 + x^2 + x^4 + x^{12} + x^{14} + x^{16})$ in $\mathbb{Z}[x]$. -/
theorem consecCPoly_twentyFour_eq_mul :
    consecCPoly ℤ 24 =
      (1 + X + X ^ 6 + X ^ 7) * (1 + X ^ 2 + X ^ 4 + X ^ 12 + X ^ 14 + X ^ 16) := by
  rw [consecCPoly_eq_sum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring

/-- Strengthened counterexample at $n = 24$: there exist two non-trivial $c$-polynomials
$A, B \in \mathbb{Z}[x]$ with $C_{\langle 24 \rangle} = A B$ such that neither $A$ nor $B$ has the
form $C_{\langle r \rangle}(x^a)$ for any $r, a \in \mathbb{N}$. -/
theorem carlitzMoser_counterexample_twentyFour :
    ∃ A B : Polynomial ℤ, IsNontrivialCPoly A ∧ IsNontrivialCPoly B ∧
      consecCPoly ℤ 24 = A * B ∧
      (∀ r a, A ≠ (consecCPoly ℤ r).comp (X ^ a)) ∧
      (∀ r a, B ≠ (consecCPoly ℤ r).comp (X ^ a)) := by
  obtain ⟨hA_nt, hA_ne⟩ := cm_factor_one_add_X_add_X6_add_X7
  let B : Polynomial ℤ := 1 + X ^ 2 + X ^ 4 + X ^ 12 + X ^ 14 + X ^ 16
  have hB : B = cPoly ℤ {0, 2, 4, 12, 14, 16} := by simp [B, cPoly_def]; ring
  have hB_nt : IsNontrivialCPoly B := by
    rw [hB, isNontrivialCPoly_cPoly_iff]; exact ⟨⟨0, by decide⟩, by decide⟩
  refine ⟨1 + X + X ^ 6 + X ^ 7, B, hA_nt, hB_nt, consecCPoly_twentyFour_eq_mul, hA_ne,
    fun r a hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hc2 := congrArg (·.coeff 2) hr
    rw [hB, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), consecCPoly_comp_X_pow_zero,
      coeff_natCast_ite, ite_eq_right_iff.mpr (absurd · (by decide))] at hc2; omega
  · have hc2 := congrArg (·.coeff 2) hr
    rw [hB, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), ← expand_eq_comp_X_pow,
      coeff_expand ha] at hc2
    have ha2 : a ∣ 2 := by by_contra hnd; rw [ite_eq_right_iff.mpr (absurd · hnd)] at hc2; omega
    have hc12 := congrArg (·.coeff 12) hr; have hc6 := congrArg (·.coeff 6) hr
    rw [hB, coeff_cPoly, ite_eq_left_iff.mpr (absurd (by decide)), ← expand_eq_comp_X_pow,
      coeff_expand ha, ite_eq_left_iff.mpr (absurd (dvd_trans ha2 (by decide))),
      coeff_consecCPoly] at hc12
    rw [hB, coeff_cPoly, ite_eq_right_iff.mpr (absurd · (by decide)), ← expand_eq_comp_X_pow,
      coeff_expand ha, ite_eq_left_iff.mpr (absurd (dvd_trans ha2 (by decide))),
      coeff_consecCPoly] at hc6
    have := Nat.div_le_div_right (c := a) (by decide : 6 ≤ 12)
    split_ifs at hc12 hc6 <;> omega

end Papers.arxiv_2609_38567
