module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.LinearFormSieve

/-!
# Multi-Divisor Function $\tau_w(m)$ and Elementary Power-Mean Bounds

Auxiliary divisor-function identities, harmonic power bounds, and finite power-mean inequalities
supporting the Selberg sieve estimate in `Papers.arxiv_2606_06118.SieveBound` for Yuchen Ding
and Liangxun Li, *On a conjecture on Romanoff type sumsets* (`arXiv:2606.06118`).

## Main declarations

- `Papers.arxiv_2606_06118.multiDivisorCount`: the $w$-fold divisor function $\tau_w(m)$
  counting ordered $w$-tuples of positive integers whose product equals $m$.
- `Papers.arxiv_2606_06118.multiDivisorCount_eq_pow_of_squarefree`,
  `Papers.arxiv_2606_06118.multiDivisorCount_mul_le`,
  `Papers.arxiv_2606_06118.multiDivisorCount_le_of_dvd`: submultiplicativity, divisor
  monotonicity, and squarefree evaluation $\tau_w(d) = w^{\omega(d)}$.
- `Papers.arxiv_2606_06118.harmonic_pow_le_sum_multiDivisorCount`,
  `Papers.arxiv_2606_06118.sum_multiDivisorCount_div_primeFactors_subset_le`,
  `Papers.arxiv_2606_06118.sum_multiDivisorCount_div_le_harmonic_pow`: harmonic power lower and
  upper bounds for $\sum \tau_w(m) / m$.
- `Papers.arxiv_2606_06118.prod_le_inv_card_mul_sum_pow`: AM--GM power-mean bound
  $\prod_{i \in S} f(i) \le |S|^{-1} \sum_{i \in S} f(i)^{|S|}$.

## Source correspondence

- `Ding-Li.tex`:
  - Lemma 3.1 (`\label{lem-2}`, lines 331–345) and Eq. `\eqref{eq-pro-7}` (lines 621–628).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_06118

open Finset

/-! ### 1. Multi-Divisor Function $\tau_w(m)$ -/

section MultiDivisor

/-- The $w$-fold divisor function $\tau_w(m)$ counting ordered $w$-tuples of positive integers
whose product equals $m$ ($w \ge 1$). -/
def multiDivisorCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, m => if 1 ≤ m then 1 else 0
  | w + 2, m => ∑ d ∈ m.divisors, multiDivisorCount (w + 1) d

@[simp] lemma multiDivisorCount_zero_left (m : ℕ) : multiDivisorCount 0 m = 0 := rfl

@[simp] lemma multiDivisorCount_one (m : ℕ) :
    multiDivisorCount 1 m = if 1 ≤ m then 1 else 0 := rfl

lemma multiDivisorCount_succ_succ (w m : ℕ) :
    multiDivisorCount (w + 2) m = ∑ d ∈ m.divisors, multiDivisorCount (w + 1) d := rfl

lemma multiDivisorCount_zero_right : ∀ w : ℕ, multiDivisorCount w 0 = 0
  | 0 => rfl
  | 1 => by simp
  | w + 2 => by simp [multiDivisorCount_succ_succ]

lemma multiDivisorCount_one_right : ∀ w : ℕ, 1 ≤ w → multiDivisorCount w 1 = 1
  | 0, hw => by omega
  | 1, _ => by simp
  | w + 2, _ => by
    rw [multiDivisorCount_succ_succ, Nat.divisors_one, Finset.sum_singleton]
    exact multiDivisorCount_one_right (w + 1) (by omega)

lemma multiDivisorCount_prime : ∀ (w : ℕ) {p : ℕ}, p.Prime →
    multiDivisorCount (w + 1) p = w + 1
  | 0, _, hp => by simp [multiDivisorCount_one, hp.one_le]
  | w + 1, p, hp => by
    rw [multiDivisorCount_succ_succ, hp.divisors, Finset.sum_pair hp.ne_one.symm,
      multiDivisorCount_one_right (w + 1) (by omega), multiDivisorCount_prime w hp]
    omega

lemma multiDivisorCount_mul_le : ∀ (w m₁ m₂ : ℕ),
    multiDivisorCount w (m₁ * m₂) ≤ multiDivisorCount w m₁ * multiDivisorCount w m₂
  | 0, _, _ => by simp
  | 1, m₁, m₂ => by
    simp only [multiDivisorCount_one]
    by_cases hm₁ : 1 ≤ m₁ <;> by_cases hm₂ : 1 ≤ m₂
    · have : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁ hm₂
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
  | w + 2, m₁, m₂ => by
    rcases eq_or_ne m₁ 0 with rfl | hm₁
    · simp [multiDivisorCount_zero_right]
    rcases eq_or_ne m₂ 0 with rfl | hm₂
    · simp [multiDivisorCount_zero_right]
    rw [multiDivisorCount_succ_succ, multiDivisorCount_succ_succ, multiDivisorCount_succ_succ,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsub : (m₁ * m₂).divisors ⊆
        (m₁.divisors ×ˢ m₂.divisors).image fun ab : ℕ × ℕ ↦ ab.1 * ab.2 := by
      intro d hd
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨ha, hm₁⟩, Nat.mem_divisors.mpr ⟨hb, hm₂⟩⟩, rfl⟩
    calc ∑ d ∈ (m₁ * m₂).divisors, multiDivisorCount (w + 1) d
        ≤ ∑ d ∈ (m₁.divisors ×ˢ m₂.divisors).image (fun ab : ℕ × ℕ ↦ ab.1 * ab.2),
            multiDivisorCount (w + 1) d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ ab ∈ m₁.divisors ×ˢ m₂.divisors, multiDivisorCount (w + 1) (ab.1 * ab.2) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _
      _ ≤ ∑ ab ∈ m₁.divisors ×ˢ m₂.divisors,
            multiDivisorCount (w + 1) ab.1 * multiDivisorCount (w + 1) ab.2 :=
          Finset.sum_le_sum fun ab _ ↦ multiDivisorCount_mul_le (w + 1) ab.1 ab.2
      _ = ∑ a ∈ m₁.divisors, ∑ b ∈ m₂.divisors,
            multiDivisorCount (w + 1) a * multiDivisorCount (w + 1) b :=
          Finset.sum_product _ _ _

lemma multiDivisorCount_mul_of_coprime : ∀ (w : ℕ) {m₁ m₂ : ℕ}, m₁.Coprime m₂ →
    multiDivisorCount w (m₁ * m₂) = multiDivisorCount w m₁ * multiDivisorCount w m₂
  | 0, _, _, _ => by simp
  | 1, m₁, m₂, _ => by
    simp only [multiDivisorCount_one]
    by_cases hm₁ : 1 ≤ m₁ <;> by_cases hm₂ : 1 ≤ m₂
    · have : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁ hm₂
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
    · have : ¬ 1 ≤ m₁ * m₂ := by nlinarith
      simp [hm₁, hm₂, this]
  | w + 2, m₁, m₂, hcop => by
    rcases eq_or_ne m₁ 0 with rfl | hm₁
    · simp [multiDivisorCount_zero_right]
    rcases eq_or_ne m₂ 0 with rfl | hm₂
    · simp [multiDivisorCount_zero_right]
    rw [multiDivisorCount_succ_succ, multiDivisorCount_succ_succ, multiDivisorCount_succ_succ,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have heq_div : (m₁ * m₂).divisors =
        (m₁.divisors ×ˢ m₂.divisors).image fun ab : ℕ × ℕ ↦ ab.1 * ab.2 := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
      refine ⟨fun ⟨hdvd, _⟩ ↦ ?_, ?_⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
        exact ⟨(a, b), ⟨⟨ha, hm₁⟩, ⟨hb, hm₂⟩⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
        exact ⟨mul_dvd_mul ha hb, mul_ne_zero hm₁ hm₂⟩
    have hinj : Set.InjOn (fun ab : ℕ × ℕ ↦ ab.1 * ab.2)
        ((m₁.divisors ×ˢ m₂.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp h₁ with ⟨ha₁, hb₁⟩
      rcases Finset.mem_product.mp h₂ with ⟨ha₂, hb₂⟩
      have hcop1 : a₁.Coprime b₂ :=
        (hcop.coprime_dvd_left (Nat.mem_divisors.mp ha₁).1).coprime_dvd_right
          (Nat.mem_divisors.mp hb₂).1
      have hcop2 : a₂.Coprime b₁ :=
        (hcop.coprime_dvd_left (Nat.mem_divisors.mp ha₂).1).coprime_dvd_right
          (Nat.mem_divisors.mp hb₁).1
      have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
        (hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
      subst ha_eq
      exact Prod.ext rfl (mul_left_cancel₀ (Nat.pos_of_mem_divisors ha₁).ne' heq)
    rw [heq_div, Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    exact multiDivisorCount_mul_of_coprime (w + 1)
      ((hcop.coprime_dvd_left (Nat.mem_divisors.mp ha).1).coprime_dvd_right
        (Nat.mem_divisors.mp hb).1)

lemma multiDivisorCount_eq_pow_of_squarefree {w : ℕ} (hw : 1 ≤ w) {d : ℕ}
    (hd : Squarefree d) :
    multiDivisorCount w d = w ^ d.primeFactors.card := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hw
  have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      multiDivisorCount (u + 1) (∏ p ∈ S, p) = (u + 1) ^ S.card := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      rw [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact multiDivisorCount_one_right (u + 1) (by omega)
    | cons p T hpT ih =>
      intro hST
      have hp := hST p (Finset.mem_cons_self p T)
      have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hST q (Finset.mem_cons_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq ↦ hpT (heq ▸ hq)
      rw [Finset.prod_cons, Finset.card_cons, pow_succ',
        multiDivisorCount_mul_of_coprime (u + 1) hcop, multiDivisorCount_prime u hp, ih hT]
  have hkey := hpf d.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  rwa [Nat.prod_primeFactors_of_squarefree hd] at hkey

lemma multiDivisorCount_le_of_dvd : ∀ (w : ℕ) {m₁ m₂ : ℕ},
    1 ≤ m₂ → m₁ ∣ m₂ → multiDivisorCount w m₁ ≤ multiDivisorCount w m₂
  | 0, _, _, _, _ => le_rfl
  | 1, m₁, m₂, hm₂, _ => by
    simp only [multiDivisorCount_one, hm₂, ↓reduceIte]
    split_ifs <;> omega
  | w + 2, m₁, m₂, hm₂, hdvd => by
    rw [multiDivisorCount_succ_succ, multiDivisorCount_succ_succ]
    have hm₂0 : m₂ ≠ 0 := by omega
    exact Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hm₂0 hdvd)

/-! ### 2. Harmonic Power Bounds and Finite AM--GM Inequalities -/

lemma harmonic_pow_le_sum_multiDivisorCount : ∀ (u z₀ z : ℕ),
    1 ≤ z₀ → z₀ ^ (u + 1) ≤ z →
      (∑ a ∈ Finset.Icc 1 z₀, (a : ℝ)⁻¹) ^ (u + 1) ≤
        ∑ m ∈ Finset.Icc 1 z, (multiDivisorCount (u + 1) m : ℝ) / (m : ℝ)
  | 0, z₀, z, hz₀, hz_pow => by
    rw [pow_one] at hz_pow ⊢
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hz_pow)
      fun _ _ _ ↦ by positivity).trans_eq ?_
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    simp only [Nat.zero_add, multiDivisorCount_one, hm1, ↓reduceIte, Nat.cast_one, one_div]
  | u + 1, z₀, z, hz₀, hz_pow => by
    have hz₀_pos : 0 < z₀ := by omega
    have hz₀_le_z : z₀ ≤ z := by
      calc z₀ = z₀ ^ 1 := (pow_one z₀).symm
        _ ≤ z₀ ^ (u + 2) := Nat.pow_le_pow_right hz₀_pos (by omega)
        _ ≤ z := hz_pow
    have ih_bound : ∀ a ∈ Finset.Icc 1 z₀,
        (∑ b ∈ Finset.Icc 1 z₀, (b : ℝ)⁻¹) ^ (u + 1) ≤
          ∑ d ∈ Finset.Icc 1 (z / a), (multiDivisorCount (u + 1) d : ℝ) / (d : ℝ) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have haz₀ : a ≤ z₀ := (Finset.mem_Icc.mp ha).2
      refine harmonic_pow_le_sum_multiDivisorCount u z₀ (z / a) hz₀ ?_
      rw [Nat.le_div_iff_mul_le ha1]
      calc z₀ ^ (u + 1) * a ≤ z₀ ^ (u + 1) * z₀ := Nat.mul_le_mul_left _ haz₀
        _ = z₀ ^ (u + 2) := (pow_succ z₀ (u + 1)).symm
        _ ≤ z := hz_pow
    have hsplit_sum :
        (∑ m ∈ Finset.Icc 1 z, (multiDivisorCount (u + 2) m : ℝ) / (m : ℝ)) =
          ∑ a ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 (z / a),
            (a : ℝ)⁻¹ * ((multiDivisorCount (u + 1) d : ℝ) / (d : ℝ)) := by
      let g_sig : (Σ a : ℕ, ℕ) → ℕ := fun p ↦ p.1 * p.2
      have hmaps : ∀ p ∈ (Finset.Icc 1 z).sigma (fun a ↦ Finset.Icc 1 (z / a)),
          g_sig p ∈ Finset.Icc 1 z := fun p hp ↦ by
        rcases Finset.mem_sigma.mp hp with ⟨ha, hd⟩
        rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hda⟩
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hd1,
          (Nat.mul_le_mul_left p.1 hda).trans (Nat.mul_div_le z p.1)⟩
      have hsigma : (∑ a ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 (z / a),
          (a : ℝ)⁻¹ * ((multiDivisorCount (u + 1) d : ℝ) / (d : ℝ))) =
          ∑ p ∈ (Finset.Icc 1 z).sigma (fun a ↦ Finset.Icc 1 (z / a)),
            (p.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) p.2 : ℝ) / (p.2 : ℝ)) :=
        (Finset.sum_sigma (Finset.Icc 1 z) (fun a ↦ Finset.Icc 1 (z / a))
          (fun p ↦ (p.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) p.2 : ℝ) / (p.2 : ℝ)))).symm
      rw [hsigma, ← Finset.sum_fiberwise_of_maps_to (g := g_sig) hmaps]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : m ≠ 0 := by omega
      rw [multiDivisorCount_succ_succ, Nat.cast_sum, div_eq_mul_inv]
      let g : ℕ → Σ a : ℕ, ℕ := fun d ↦ ⟨m / d, d⟩
      have hinj : Set.InjOn g (m.divisors : Set ℕ) := fun _ _ _ _ h ↦ congrArg Sigma.snd h
      have hbij : m.divisors.image g =
          ((Finset.Icc 1 z).sigma fun a ↦ Finset.Icc 1 (z / a)).filter fun p ↦ g_sig p = m := by
        ext ⟨a, d⟩
        simp only [Finset.mem_image, Nat.mem_divisors, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_Icc, g, g_sig, Sigma.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨d', ⟨hd'm, _⟩, ha_eq, rfl⟩
          subst ha_eq
          have hd'1 : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'm hm1
          have hmul_eq : m / d' * d' = m := Nat.div_mul_cancel hd'm
          have ha1 : 1 ≤ m / d' :=
            Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul_eq; omega
          refine ⟨⟨⟨ha1, (Nat.div_le_self m d').trans (Finset.mem_Icc.mp hm).2⟩,
            ⟨hd'1, (Nat.le_div_iff_mul_le ha1).mpr
              ((Nat.mul_comm d' (m / d')).trans_le
                (hmul_eq.le.trans (Finset.mem_Icc.mp hm).2))⟩⟩, hmul_eq⟩
        · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, rfl⟩
          exact ⟨d, ⟨dvd_mul_left d a, hm0⟩,
            ⟨Nat.mul_div_cancel a (Nat.pos_of_ne_zero (right_ne_zero_of_mul hm0)), HEq.rfl⟩⟩
      rw [← hbij, Finset.sum_image hinj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hm_eq : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdm
      dsimp [g]
      rw [← hm_eq, mul_inv, div_eq_mul_inv]
      ring
    calc (∑ a ∈ Finset.Icc 1 z₀, (a : ℝ)⁻¹) ^ (u + 2)
        = (∑ a ∈ Finset.Icc 1 z₀, (a : ℝ)⁻¹) * (∑ b ∈ Finset.Icc 1 z₀, (b : ℝ)⁻¹) ^ (u + 1) := by
          rw [pow_succ']
      _ = ∑ a ∈ Finset.Icc 1 z₀, (a : ℝ)⁻¹ * (∑ b ∈ Finset.Icc 1 z₀, (b : ℝ)⁻¹) ^ (u + 1) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 z₀, (a : ℝ)⁻¹ *
            ∑ d ∈ Finset.Icc 1 (z / a), (multiDivisorCount (u + 1) d : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum fun a ha ↦
            mul_le_mul_of_nonneg_left (ih_bound a ha) (inv_nonneg.mpr (Nat.cast_nonneg a))
      _ ≤ ∑ a ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 (z / a),
            (a : ℝ)⁻¹ * ((multiDivisorCount (u + 1) d : ℝ) / (d : ℝ)) := by
          simp_rw [← Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hz₀_le_z)
            fun a _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg a))
              (Finset.sum_nonneg fun d _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d))
      _ = ∑ m ∈ Finset.Icc 1 z, (multiDivisorCount (u + 2) m : ℝ) / (m : ℝ) := hsplit_sum.symm

lemma sum_multiDivisorCount_div_primeFactors_subset_le : ∀ (u : ℕ) {S : Finset ℕ},
    (∀ p ∈ S, p.Prime) → ∀ z : ℕ,
      (∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ ↦ m.primeFactors ⊆ S),
        (multiDivisorCount (u + 1) m : ℝ) / (m : ℝ)) ≤
        ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ (u + 1)
  | 0, S, hS, z => by
    have hcongr : (∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ ↦ m.primeFactors ⊆ S),
        (multiDivisorCount 1 m : ℝ) / (m : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ ↦ m.primeFactors ⊆ S), (m : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      simp only [multiDivisorCount_one, hm1, ↓reduceIte, Nat.cast_one, one_div]
    rw [hcongr]
    simpa [pow_one] using Finset.sum_inv_primeFactors_subset_le hS z
  | u + 1, S, hS, z => by
    let U_S := (Finset.Icc 1 z).filter (fun m : ℕ ↦ m.primeFactors ⊆ S)
    have hterm_le : ∀ m ∈ U_S,
        (multiDivisorCount (u + 2) m : ℝ) / (m : ℝ) ≤
          ∑ ab ∈ (U_S ×ˢ U_S).filter (fun ab : ℕ × ℕ ↦ ab.1 * ab.2 = m),
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmS⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmz⟩
      have hm0 : m ≠ 0 := by omega
      rw [multiDivisorCount_succ_succ, Nat.cast_sum, div_eq_mul_inv]
      let g : ℕ → ℕ × ℕ := fun d ↦ (m / d, d)
      have hinj : Set.InjOn g (m.divisors : Set ℕ) := fun _ _ _ _ h ↦ (Prod.mk.inj h).2
      have hmaps : ∀ d ∈ m.divisors,
          g d ∈ (U_S ×ˢ U_S).filter (fun ab : ℕ × ℕ ↦ ab.1 * ab.2 = m) := by
        intro d hd
        have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
        have hmul : m / d * d = m := Nat.div_mul_cancel hdm
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm1
        have ha1 : 1 ≤ m / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
        have hd_pf : d.primeFactors ⊆ S := fun p hp ↦ hmS (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hdm, hm0⟩)
        have ha_pf : (m / d).primeFactors ⊆ S := fun p hp ↦ hmS (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hdm), hm0⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, (Nat.div_le_self m d).trans hmz⟩, ha_pf⟩,
           Finset.mem_filter.mpr
             ⟨Finset.mem_Icc.mpr ⟨hd1, (Nat.le_of_dvd hm1 hdm).trans hmz⟩, hd_pf⟩⟩,
          hmul⟩
      calc (∑ d ∈ m.divisors, (multiDivisorCount (u + 1) d : ℝ)) * (m : ℝ)⁻¹
          = ∑ d ∈ m.divisors,
              ((g d).1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) (g d).2 : ℝ) * ((g d).2 : ℝ)⁻¹) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
            have hm_eq : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel hdm
            dsimp [g]
            rw [← hm_eq, mul_inv]
            ring
        _ = ∑ ab ∈ m.divisors.image g,
              (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_image hinj]
        _ ≤ ∑ ab ∈ (U_S ×ˢ U_S).filter (fun ab : ℕ × ℕ ↦ ab.1 * ab.2 = m),
              (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              fun _ _ _ ↦ by positivity
    have hsum_all :
        (∑ m ∈ U_S, ∑ ab ∈ (U_S ×ˢ U_S).filter (fun ab : ℕ × ℕ ↦ ab.1 * ab.2 = m),
          (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ))) ≤
          ∑ ab ∈ U_S ×ˢ U_S,
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ab _ ↦ ?_
      by_cases hmem : ab.1 * ab.2 ∈ U_S
      · have h1 : (∑ m ∈ U_S, if ab.1 * ab.2 = m then
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) else 0) =
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) := by
          simp_rw [eq_comm (a := ab.1 * ab.2)]
          rw [Finset.sum_ite_eq' U_S (ab.1 * ab.2), ite_eq_left hmem]
        rw [h1]
      · have h1 : (∑ m ∈ U_S, if ab.1 * ab.2 = m then
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) else 0) = 0 :=
          Finset.sum_eq_zero fun m hm ↦
            ite_eq_right fun (heq : ab.1 * ab.2 = m) ↦ hmem (heq.symm ▸ hm)
        rw [h1]; positivity
    have hprod_nn : 0 ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).one_le
      have hpinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      exact inv_nonneg.mpr (by linarith)
    calc ∑ m ∈ U_S, (multiDivisorCount (u + 2) m : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ U_S, ∑ ab ∈ (U_S ×ˢ U_S).filter (fun ab : ℕ × ℕ ↦ ab.1 * ab.2 = m),
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ ab ∈ U_S ×ˢ U_S,
            (ab.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) ab.2 : ℝ) / (ab.2 : ℝ)) := hsum_all
      _ = (∑ a ∈ U_S, (a : ℝ)⁻¹) *
            (∑ b ∈ U_S, (multiDivisorCount (u + 1) b : ℝ) / (b : ℝ)) := by
          rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ (u + 1)) :=
          mul_le_mul (Finset.sum_inv_primeFactors_subset_le hS z)
            (sum_multiDivisorCount_div_primeFactors_subset_le u hS z)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) hprod_nn
      _ = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ (u + 2) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [← pow_succ' _ (u + 1)]

lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ w : ℕ, 1 - (w : ℝ) * x ≤ (1 - x) ^ w
  | 0 => by simp
  | w + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 w
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((w + 1 : ℕ) : ℝ) * x
        ≤ (1 - (w : ℝ) * x) * (1 - x) := by push_cast; nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ w * (1 - x) := mul_le_mul_of_nonneg_right ih h1x
      _ = (1 - x) ^ (w + 1) := (pow_succ (1 - x) w).symm

lemma sum_multiDivisorCount_div_le_harmonic_pow : ∀ (u z : ℕ),
    (∑ m ∈ Finset.Icc 1 z, (multiDivisorCount (u + 1) m : ℝ) / (m : ℝ)) ≤
      (∑ a ∈ Finset.Icc 1 z, (a : ℝ)⁻¹) ^ (u + 1)
  | 0, z => by
    rw [pow_one]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    simp only [Nat.zero_add, multiDivisorCount_one, hm1, ↓reduceIte, Nat.cast_one, one_div]
    exact le_rfl
  | u + 1, z => by
    have hsplit : (∑ m ∈ Finset.Icc 1 z, (multiDivisorCount (u + 2) m : ℝ) / (m : ℝ)) =
        ∑ a ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 (z / a),
          (a : ℝ)⁻¹ * ((multiDivisorCount (u + 1) d : ℝ) / (d : ℝ)) := by
      let g_sig : (Σ a : ℕ, ℕ) → ℕ := fun p ↦ p.1 * p.2
      have hmaps : ∀ p ∈ (Finset.Icc 1 z).sigma (fun a ↦ Finset.Icc 1 (z / a)),
          g_sig p ∈ Finset.Icc 1 z := fun p hp ↦ by
        rcases Finset.mem_sigma.mp hp with ⟨ha, hd⟩
        rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
        rcases Finset.mem_Icc.mp hd with ⟨hd1, hda⟩
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hd1,
          (Nat.mul_le_mul_left p.1 hda).trans (Nat.mul_div_le z p.1)⟩
      have hsigma : (∑ a ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 (z / a),
          (a : ℝ)⁻¹ * ((multiDivisorCount (u + 1) d : ℝ) / (d : ℝ))) =
          ∑ p ∈ (Finset.Icc 1 z).sigma (fun a ↦ Finset.Icc 1 (z / a)),
            (p.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) p.2 : ℝ) / (p.2 : ℝ)) :=
        (Finset.sum_sigma (Finset.Icc 1 z) (fun a ↦ Finset.Icc 1 (z / a))
          (fun p ↦ (p.1 : ℝ)⁻¹ * ((multiDivisorCount (u + 1) p.2 : ℝ) / (p.2 : ℝ)))).symm
      rw [hsigma, ← Finset.sum_fiberwise_of_maps_to (g := g_sig) hmaps]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm0 : m ≠ 0 := by omega
      rw [multiDivisorCount_succ_succ, Nat.cast_sum, div_eq_mul_inv]
      let g : ℕ → Σ a : ℕ, ℕ := fun d ↦ ⟨m / d, d⟩
      have hinj : Set.InjOn g (m.divisors : Set ℕ) := fun _ _ _ _ h ↦ congrArg Sigma.snd h
      have hbij : m.divisors.image g =
          ((Finset.Icc 1 z).sigma fun a ↦ Finset.Icc 1 (z / a)).filter fun p ↦ g_sig p = m := by
        ext ⟨a, d⟩
        simp only [Finset.mem_image, Nat.mem_divisors, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_Icc, g, g_sig, Sigma.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨d', ⟨hd'm, _⟩, ha_eq, rfl⟩
          subst ha_eq
          have hd'1 : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'm hm1
          have hmul_eq : m / d' * d' = m := Nat.div_mul_cancel hd'm
          have ha1 : 1 ≤ m / d' :=
            Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul_eq; omega
          refine ⟨⟨⟨ha1, (Nat.div_le_self m d').trans (Finset.mem_Icc.mp hm).2⟩,
            ⟨hd'1, (Nat.le_div_iff_mul_le ha1).mpr
              ((Nat.mul_comm d' (m / d')).trans_le
                (hmul_eq.le.trans (Finset.mem_Icc.mp hm).2))⟩⟩, hmul_eq⟩
        · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩⟩, rfl⟩
          exact ⟨d, ⟨dvd_mul_left d a, hm0⟩,
            ⟨Nat.mul_div_cancel a (Nat.pos_of_ne_zero (right_ne_zero_of_mul hm0)), HEq.rfl⟩⟩
      rw [← hbij, Finset.sum_image hinj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hm_eq : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdm
      dsimp [g]
      rw [← hm_eq, mul_inv, div_eq_mul_inv]
      ring
    rw [hsplit, pow_succ']
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : Finset.Icc 1 (z / a) ⊆ Finset.Icc 1 z :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self z a)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_multiDivisorCount_div_le_harmonic_pow u z)

lemma sum_Icc_inv_le_one_add_log {z : ℕ} (hz : 1 ≤ z) :
    (∑ a ∈ Finset.Icc 1 z, (a : ℝ)⁻¹) ≤ 1 + Real.log (z : ℝ) := by
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ))⁻¹ ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      push_cast
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(((k : ℝ) + 1)⁻¹) := by
        field_simp; ring
      linarith
    push_cast at hstep ⊢
    linarith

lemma one_add_pow_le_one_add_two_pow_sub_one_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ N : ℕ, (1 + t) ^ N ≤ 1 + ((2 : ℝ) ^ N - 1) * t
  | 0 => by simp
  | N + 1 => by
    have ih := one_add_pow_le_one_add_two_pow_sub_one_mul ht0 ht1 N
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    calc (1 + t) ^ (N + 1)
        = (1 + t) ^ N * (1 + t) := pow_succ (1 + t) N
      _ ≤ (1 + ((2 : ℝ) ^ N - 1) * t) * (1 + t) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + ((2 : ℝ) ^ N - 1) * t + t * (1 + ((2 : ℝ) ^ N - 1) * t) := by ring
      _ ≤ 1 + ((2 : ℝ) ^ N - 1) * t + t * (1 + ((2 : ℝ) ^ N - 1) * 1) := by gcongr
      _ = 1 + ((2 : ℝ) ^ (N + 1) - 1) * t := by rw [pow_succ]; ring

lemma prod_le_inv_card_mul_sum_pow {ι : Type*} (S : Finset ι) (hS : 0 < S.card)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∏ i ∈ S, f i ≤ ((S.card : ℝ)⁻¹) * ∑ i ∈ S, (f i) ^ S.card := by
  by_cases hzero : ∃ i ∈ S, f i = 0
  · rcases hzero with ⟨i₀, hi₀, hfi₀⟩
    rw [Finset.prod_eq_zero hi₀ hfi₀]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hf i hi) _)
  · push Not at hzero
    have hf_pos : ∀ i ∈ S, 0 < f i := fun i hi ↦ lt_of_le_of_ne (hf i hi) (Ne.symm (hzero i hi))
    let M : ℝ := (S.card : ℝ)
    have hM_pos : 0 < M := Nat.cast_pos.mpr hS
    let A : ℝ := M⁻¹ * ∑ i ∈ S, (f i) ^ S.card
    have hA_pos : 0 < A := by
      dsimp [A]
      refine mul_pos (inv_pos.mpr hM_pos) (Finset.sum_pos (fun i hi ↦ pow_pos (hf_pos i hi) _) ?_)
      exact Finset.card_pos.mp hS
    have hterm : ∀ i ∈ S, M * Real.log (f i) - Real.log A ≤ (f i) ^ S.card / A - 1 := by
      intro i hi
      have hpow_pos : 0 < (f i) ^ S.card := pow_pos (hf_pos i hi) _
      have hlog := Real.log_le_log (div_pos hpow_pos hA_pos)
        ((Real.add_one_le_exp ((f i) ^ S.card / A - 1)).trans_eq' (by ring))
      rw [Real.log_exp, Real.log_div hpow_pos.ne' hA_pos.ne', Real.log_pow] at hlog
      dsimp [M]; linarith
    have hsum_le : M * (∑ i ∈ S, Real.log (f i)) - M * Real.log A ≤ 0 := by
      calc M * (∑ i ∈ S, Real.log (f i)) - M * Real.log A
          = ∑ i ∈ S, (M * Real.log (f i) - Real.log A) := by
              rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ S, ((f i) ^ S.card / A - 1) := Finset.sum_le_sum hterm
        _ = (∑ i ∈ S, (f i) ^ S.card) / A - M := by
              simp_rw [div_eq_mul_inv]
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = 0 := by
              dsimp [A]
              have hsum_ne : (∑ i ∈ S, (f i) ^ S.card) ≠ 0 :=
                (Finset.sum_pos (fun i hi ↦ pow_pos (hf_pos i hi) _) (Finset.card_pos.mp hS)).ne'
              field_simp [hM_pos.ne', hsum_ne]
              ring
    have hlog_prod : Real.log (∏ i ∈ S, f i) ≤ Real.log A := by
      rw [Real.log_prod fun i hi ↦ (hf_pos i hi).ne']
      nlinarith
    exact (Real.exp_log (Finset.prod_pos hf_pos)).symm.trans_le
      ((Real.exp_le_exp.mpr hlog_prod).trans_eq (Real.exp_log hA_pos))

end MultiDivisor

end Papers.arxiv_2606_06118
