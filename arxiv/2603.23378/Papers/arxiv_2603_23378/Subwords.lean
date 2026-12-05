module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_23378.SubwordDefs

/-!
# Contiguous Subword Generating Series and Prefix Words `12…h`

Formalizes Section 3 (*Counting subwords 12 and variations*, `catalan-words-extended.tex`
lines 250–320) of Helmut Prodinger, *"Letters of a given type in Catalan words: A continued
fraction approach"* (`arXiv:2603.23378v2`), under standard Lean axioms: first-return bijection
(`firstReturnEquiv`), shift recurrences and continued fractions (`subwordGF_map_add_one`,
`subwordGF_map_add`, `subwordGF_map_add_succ_eq_div`, `F_{23}`, `F_{34}`, `F_{m-1,m}`,
`F_{234}`), and prefix subwords `F_{12…h}` (`prefixCatalanGF`, `subwordGF_prefixWord_eq_inv`,
`F_{12}`, `F_{123}`, `F_{1234}`, `prose_F12_omitted_sq_ne`).
-/

public section

namespace Papers.arxiv_2603_23378

open scoped PowerSeries

/-! ### First-return bijection on Catalan words -/

private def splitAtOne : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | a :: rest => if a = 1 then ([], a :: rest) else let p := splitAtOne rest; (a :: p.1, p.2)

private lemma splitAtOne_append : ∀ l : List ℕ, (splitAtOne l).1 ++ (splitAtOne l).2 = l
  | [] => rfl
  | _ :: rest => by unfold splitAtOne; split_ifs <;> simp [splitAtOne_append rest]

private lemma splitAtOne_fst_ne_one : ∀ (l : List ℕ) (a : ℕ), a ∈ (splitAtOne l).1 → a ≠ 1
  | [], _, ha => by simp [splitAtOne] at ha
  | _ :: rest, a, ha => by
    unfold splitAtOne at ha; split_ifs at ha with hb
    · simp at ha
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hb
      · exact splitAtOne_fst_ne_one rest a ha'

private lemma splitAtOne_snd_head :
    ∀ (l : List ℕ) (h : (splitAtOne l).2 ≠ []), (splitAtOne l).2.head h = 1
  | [], h => absurd rfl h
  | _ :: rest, h => by
    unfold splitAtOne at h ⊢; split_ifs at h ⊢ with ha
    · simpa using ha
    · exact splitAtOne_snd_head rest h

private lemma splitAtOne_eq_of_append :
    ∀ (u t : List ℕ), (∀ a ∈ u, a ≠ 1) → (∀ h : t ≠ [], t.head h = 1) →
      splitAtOne (u ++ t) = (u, t)
  | [], [], _, _ => rfl
  | [], b :: rest, _, ht => by
    have hb : b = 1 := by simpa using ht (List.cons_ne_nil b rest)
    simp [splitAtOne, hb]
  | a :: us, t, hu, ht => by
    have ha : a ≠ 1 := hu a List.mem_cons_self
    have ih := splitAtOne_eq_of_append us t (fun b hb ↦ hu b (List.mem_cons_of_mem a hb)) ht
    rw [List.cons_append]
    unfold splitAtOne; split_ifs with h
    · exact absurd h ha
    · simp only [ih]

private lemma isChain_map_sub_one :
    ∀ {u : List ℕ}, u.IsChain (fun x y ↦ y ≤ x + 1) → (∀ a ∈ u, 2 ≤ a) →
      (u.map (· - 1)).IsChain (fun x y ↦ y ≤ x + 1)
  | [], _, _ | [_], _, _ => by simp
  | a :: b :: _, h, ha => by
    rw [List.isChain_cons_cons] at h
    have ha2 := ha a List.mem_cons_self
    have hb2 := ha b (List.mem_cons_of_mem a List.mem_cons_self)
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨by omega, isChain_map_sub_one h.2 fun c hc ↦ ha c (List.mem_cons_of_mem a hc)⟩

private lemma isChain_cons_one_map_add_one {m : ℕ} (s : CatalanWord m) :
    (1 :: s.letters.map (· + 1)).IsChain (fun x y ↦ y ≤ x + 1) := by
  have hstep : (s.letters.map (· + 1)).IsChain (fun x y ↦ y ≤ x + 1) :=
    List.isChain_map_of_isChain (· + 1) (fun _ _ h ↦ by omega) s.step_le
  cases hs : s.letters with
  | nil => simp
  | cons a tail =>
    have ha : a = 1 := by simpa [hs] using s.head_eq_one (by simp [hs])
    rw [hs] at hstep
    subst ha
    rw [List.map_cons]
    exact List.isChain_cons_cons.mpr ⟨by omega, hstep⟩

private lemma catalanWord_succ_eq_cons_tail {n : ℕ} (w : CatalanWord (n + 1)) :
    w.letters = 1 :: w.letters.tail ∧ w.letters.tail.length = n := by
  cases hw : w.letters with
  | nil => have := w.length_eq; simp [hw] at this
  | cons a _ =>
    have ha : a = 1 := by simpa [hw] using w.head_eq_one (by simp [hw])
    have hlen := w.length_eq; simp [hw] at hlen; simp [ha, hlen]

private def firstReturnToFun (n : ℕ) (w : CatalanWord (n + 1)) :
    Σ x : Finset.antidiagonal n, CatalanWord x.1.1 × CatalanWord x.1.2 :=
  have hwt := catalanWord_succ_eq_cons_tail w
  have hut := splitAtOne_append w.letters.tail
  have hu2 : ∀ a ∈ (splitAtOne w.letters.tail).1, 2 ≤ a := fun a ha ↦ by
    have := w.one_le_of_mem a (hwt.1 ▸ List.mem_cons_of_mem 1 (hut ▸ List.mem_append_left _ ha))
    have := splitAtOne_fst_ne_one w.letters.tail a ha; omega
  have hchain : w.letters.tail.IsChain (fun x y ↦ y ≤ x + 1) := by
    have hc := w.step_le; rw [hwt.1] at hc
    cases hrest : w.letters.tail with
    | nil => simp
    | cons _ _ => rw [hrest, List.isChain_cons_cons] at hc; exact hc.2
  have hchain' :
      ((splitAtOne w.letters.tail).1 ++ (splitAtOne w.letters.tail).2).IsChain
        (fun x y ↦ y ≤ x + 1) := by rwa [hut]
  have hboth := List.isChain_append.mp hchain'
  let hs : CatalanWord (splitAtOne w.letters.tail).1.length :=
    { letters := (splitAtOne w.letters.tail).1.map (· - 1), length_eq := List.length_map _
      one_le_of_mem := fun _ hb ↦ by
        rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := hu2 a ha; omega
      head_eq_one := fun hne ↦ by
        have hne1 : (splitAtOne w.letters.tail).1 ≠ [] := fun h0 ↦ by simp [h0] at hne
        obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil hne1
        have ha2 := hu2 a (hu ▸ List.mem_cons_self)
        have hc := w.step_le
        have h1 : (1 :: ((splitAtOne w.letters.tail).1 ++ (splitAtOne w.letters.tail).2)).IsChain
            (fun x y ↦ y ≤ x + 1) := by
          have heq : 1 :: ((splitAtOne w.letters.tail).1 ++ (splitAtOne w.letters.tail).2) =
              w.letters := by rw [hut, ← hwt.1]
          rwa [heq]
        rw [hu, List.cons_append, List.isChain_cons_cons] at h1
        have ha_eq : a = 2 := by omega
        simp [hu, ha_eq]
      step_le := isChain_map_sub_one hboth.1 hu2 }
  let ht : CatalanWord (splitAtOne w.letters.tail).2.length :=
    { letters := (splitAtOne w.letters.tail).2, length_eq := rfl
      one_le_of_mem := fun a ha ↦
        w.one_le_of_mem a (hwt.1 ▸ List.mem_cons_of_mem 1 (hut ▸ List.mem_append_right _ ha))
      head_eq_one := splitAtOne_snd_head w.letters.tail, step_le := hboth.2.1 }
  ⟨⟨((splitAtOne w.letters.tail).1.length, (splitAtOne w.letters.tail).2.length),
      Finset.mem_antidiagonal.mpr (by
        have := congrArg List.length hut; simpa [List.length_append, hwt.2] using this)⟩,
    hs, ht⟩

private def firstReturnInvFun (n : ℕ)
    (z : Σ x : Finset.antidiagonal n, CatalanWord x.1.1 × CatalanWord x.1.2) :
    CatalanWord (n + 1) where
  letters := (1 :: z.2.1.letters.map (· + 1)) ++ z.2.2.letters
  length_eq := by
    have := Finset.mem_antidiagonal.mp z.1.2; simp [z.2.1.length_eq, z.2.2.length_eq]; omega
  one_le_of_mem a ha := by
    rw [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at ha
    rcases ha with rfl | ⟨b, hb, rfl⟩ | ha
    · exact le_refl 1
    · have := z.2.1.one_le_of_mem b hb; omega
    · exact z.2.2.one_le_of_mem a ha
  head_eq_one _ := rfl
  step_le := by
    refine List.isChain_append.mpr ⟨isChain_cons_one_map_add_one z.2.1, z.2.2.step_le, ?_⟩
    intro _ _ y hy; cases ht : z.2.2.letters with
    | nil => simp [ht] at hy
    | cons b _ =>
      have hb : b = 1 := by simpa [ht] using z.2.2.head_eq_one (by simp [ht])
      simp only [ht, List.head?_cons, Option.mem_def, Option.some.injEq] at hy; omega

private lemma firstReturnSigma_ext {n : ℕ}
    {z₁ z₂ : Σ x : Finset.antidiagonal n, CatalanWord x.1.1 × CatalanWord x.1.2}
    (hx : z₁.1 = z₂.1) (hs : z₁.2.1.letters = z₂.2.1.letters)
    (ht : z₁.2.2.letters = z₂.2.2.letters) : z₁ = z₂ := by
  rcases z₁ with ⟨⟨⟨a₁, b₁⟩, h₁⟩, s₁, t₁⟩; rcases z₂ with ⟨⟨⟨a₂, b₂⟩, h₂⟩, s₂, t₂⟩
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at hx; rcases hx with ⟨rfl, rfl⟩
  congr 1; exact Prod.ext (CatalanWord.ext hs) (CatalanWord.ext ht)

/-- Constructive first-return equivalence decomposing a nonempty Catalan word of length `n + 1`
at its first return to `1` into `(1 :: s.letters.map (· + 1)) ++ t.letters`. -/
def firstReturnEquiv (n : ℕ) :
    CatalanWord (n + 1) ≃
      Σ x : Finset.antidiagonal n, CatalanWord x.1.1 × CatalanWord x.1.2 where
  toFun := firstReturnToFun n
  invFun := firstReturnInvFun n
  left_inv w := by
    apply CatalanWord.ext
    have hinv : (firstReturnInvFun n (firstReturnToFun n w)).letters =
        (1 :: ((splitAtOne w.letters.tail).1.map (· - 1)).map (· + 1)) ++
          (splitAtOne w.letters.tail).2 := rfl
    have hmap : ((splitAtOne w.letters.tail).1.map (· - 1)).map (· + 1) =
        (splitAtOne w.letters.tail).1 := by
      rw [List.map_map]
      refine (List.map_congr_left fun a ha ↦ ?_).trans (List.map_id _)
      have := splitAtOne_fst_ne_one w.letters.tail a ha
      have := w.one_le_of_mem a (List.mem_of_mem_tail
        (splitAtOne_append w.letters.tail ▸ List.mem_append_left _ ha))
      dsimp; omega
    rw [hinv, List.cons_append, hmap, splitAtOne_append, ← (catalanWord_succ_eq_cons_tail w).1]
  right_inv z := by
    rcases z with ⟨x, s, t⟩
    have hne : ∀ b ∈ s.letters.map (· + 1), b ≠ 1 := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := s.one_le_of_mem a ha; omega
    have hsplit := splitAtOne_eq_of_append (s.letters.map (· + 1)) t.letters hne t.head_eq_one
    have htail : (firstReturnInvFun n ⟨x, s, t⟩).letters.tail =
        s.letters.map (· + 1) ++ t.letters := rfl
    apply firstReturnSigma_ext
    · apply Subtype.ext; apply Prod.ext
      · dsimp [firstReturnToFun]; rw [htail, hsplit, List.length_map, s.length_eq]
      · dsimp [firstReturnToFun]; rw [htail, hsplit, t.length_eq]
    · dsimp [firstReturnToFun]; rw [htail, hsplit, List.map_map]
      exact (List.map_congr_left fun a _ ↦ Nat.add_sub_cancel a 1).trans (List.map_id _)
    · dsimp [firstReturnToFun]; rw [htail, hsplit]

@[simp]
theorem firstReturnEquiv_symm_letters (n : ℕ) (x : Finset.antidiagonal n)
    (s : CatalanWord x.1.1) (t : CatalanWord x.1.2) :
    ((firstReturnEquiv n).symm ⟨x, s, t⟩).letters = (1 :: s.letters.map (· + 1)) ++ t.letters := by
  rfl

private lemma prefix_map_add_one_iff :
    ∀ (l₁ l₂ : List ℕ), l₁.map (· + 1) <+: l₂.map (· + 1) ↔ l₁ <+: l₂
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: as, _ :: bs => by
    simp only [List.map_cons, List.cons_prefix_cons, Nat.add_right_cancel_iff]
    exact and_congr_right fun _ ↦ prefix_map_add_one_iff as bs

/-- Splitting subword counts across first-return when all letters of `p₀ :: ps` are `≥ 2`. -/
theorem countSubword_firstReturn_of_ge_two {n : ℕ} {x : Finset.antidiagonal n}
    (s : CatalanWord x.1.1) (t : CatalanWord x.1.2) {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 2 ≤ p₀) (hps : ∀ b ∈ ps, 2 ≤ b) :
    countSubword (p₀ :: ps) ((1 :: s.letters.map (· + 1)) ++ t.letters) =
      countSubword (p₀ :: ps) (s.letters.map (· + 1)) + countSubword (p₀ :: ps) t.letters := by
  rw [List.cons_append, countSubword_cons_of_ne_head (by omega),
    countSubword_append_of_head_eq_one hps t.head_eq_one]

/-- Splitting contiguous subword counts of `prefixWord (h + 1)` across first-return. -/
theorem countSubword_firstReturn_prefixWord {n : ℕ} {x : Finset.antidiagonal n}
    (s : CatalanWord x.1.1) (t : CatalanWord x.1.2) (h : ℕ) :
    countSubword (prefixWord (h + 1)) ((1 :: s.letters.map (· + 1)) ++ t.letters) =
      (if prefixWord h <+: s.letters then 1 else 0) +
        countSubword (prefixWord (h + 1)) t.letters := by
  let ps : List ℕ := (prefixWord h).map (· + 1)
  have hps : ∀ b ∈ ps, 2 ≤ b := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := (mem_prefixWord.mp ha).1; omega
  have hpre : ((1 :: ps) <+: 1 :: (s.letters.map (· + 1) ++ t.letters)) ↔
      (prefixWord h <+: s.letters) := by
    simp only [List.cons_prefix_cons, true_and, prefix_append_of_ge_two hps t.head_eq_one]
    exact prefix_map_add_one_iff (prefixWord h) s.letters
  have hzero : countSubword (1 :: ps) (s.letters.map (· + 1)) = 0 := by
    apply countSubword_cons_of_forall_mem_ne
    intro b hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := s.one_le_of_mem a ha; omega
  rw [prefixWord_succ, List.cons_append, countSubword_cons]
  change (if (1 :: ps) <+: 1 :: (s.letters.map (· + 1) ++ t.letters) then 1 else 0) +
      countSubword (1 :: ps) (s.letters.map (· + 1) ++ t.letters) = _
  simp only [hpre, countSubword_append_of_head_eq_one hps t.head_eq_one, hzero, zero_add]
  rfl

/-! ### Shift recurrence and iterated continued fractions -/

private lemma eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R}
    (h : a * b = 1) : a = Ring.inverse b := by
  have hu : IsUnit b := isUnit_iff_exists_inv'.mpr ⟨a, h⟩
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel b hu, mul_one]
    _ = (a * b) * Ring.inverse b := by rw [← mul_assoc]
    _ = Ring.inverse b := by rw [h, one_mul]

private lemma sum_catalanWord_succ_eq_coeff_mul {A : Type*} [CommRing A] (n : ℕ)
    (P Q : A⟦X⟧) (H : CatalanWord (n + 1) → A)
    (f : ∀ {m : ℕ}, CatalanWord m → A) (g : ∀ {m : ℕ}, CatalanWord m → A)
    (hf : ∀ m, PowerSeries.coeff m P = ∑ s : CatalanWord m, f s)
    (hg : ∀ m, PowerSeries.coeff m Q = ∑ t : CatalanWord m, g t)
    (hH : ∀ (x : Finset.antidiagonal n) (s : CatalanWord x.1.1) (t : CatalanWord x.1.2),
      H ((firstReturnEquiv n).symm ⟨x, s, t⟩) = f s * g t) :
    ∑ u : CatalanWord (n + 1), H u = PowerSeries.coeff n (P * Q) := by
  rw [← Fintype.sum_equiv (firstReturnEquiv n).symm
    (fun z ↦ H ((firstReturnEquiv n).symm z)) H (fun _ ↦ rfl)]
  have hterm : ∀ z : (Σ x : Finset.antidiagonal n, CatalanWord x.1.1 × CatalanWord x.1.2),
      H ((firstReturnEquiv n).symm z) = f z.2.1 * g z.2.2 := fun ⟨x, s, t⟩ ↦ hH x s t
  simp_rw [hterm, Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  rw [Finset.sum_coe_sort (Finset.antidiagonal n)
      (fun p ↦ (∑ s : CatalanWord p.1, f s) * (∑ t : CatalanWord p.2, g t)),
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hf x.1, hg x.2]

private lemma subwordGF_map_add_one_rec {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (w : A) :
    subwordGF ((p₀ :: ps).map (· + 1)) w =
      1 + PowerSeries.X * (subwordGF (p₀ :: ps) w * subwordGF ((p₀ :: ps).map (· + 1)) w) := by
  ext n; cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
  | succ n =>
    have hps2 : ∀ b ∈ ps.map (· + 1), 2 ≤ b := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := hps a ha; omega
    simp only [coeff_subwordGF, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, PowerSeries.coeff_succ_X_mul]
    refine sum_catalanWord_succ_eq_coeff_mul n _ _ _ _ _
      (coeff_subwordGF (p₀ :: ps) w) (coeff_subwordGF ((p₀ :: ps).map (· + 1)) w) ?_
    intro _ s t
    have hmap : ((p₀ + 1) :: ps.map (· + 1)) = (p₀ :: ps).map (· + 1) := rfl
    rw [firstReturnEquiv_symm_letters, List.map_cons,
      countSubword_firstReturn_of_ge_two s t (by omega) hps2, hmap,
      countSubword_map_add (p₀ :: ps) s.letters 1, pow_add]

/-- Clearing-denominator shift recurrence `F_{pat + 1}(z, w) · (1 - z F_{pat}(z, w)) = 1`. -/
theorem subwordGF_map_add_one_mul {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (w : A) :
    subwordGF ((p₀ :: ps).map (· + 1)) w * (1 - PowerSeries.X * subwordGF (p₀ :: ps) w) = 1 := by
  have h := subwordGF_map_add_one_rec hp₀ hps w; linear_combination h

/-- General shift recurrence `F_{pat + 1}(z, w) = (1 - z F_{pat}(z, w))⁻¹`. -/
theorem subwordGF_map_add_one {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (w : A) :
    subwordGF ((p₀ :: ps).map (· + 1)) w =
      Ring.inverse (1 - PowerSeries.X * subwordGF (p₀ :: ps) w) :=
  eq_ringInverse_of_mul_eq_one (subwordGF_map_add_one_mul hp₀ hps w)

/-- Iterated continued-fraction representation of shifted patterns `pat.map (· + m)`. -/
theorem subwordGF_map_add {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (m : ℕ) (w : A) :
    subwordGF ((p₀ :: ps).map (· + m)) w = unwindCF (fun _ ↦ 1) m (subwordGF (p₀ :: ps) w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmap : (p₀ :: ps).map (· + (m + 1)) = ((p₀ + m) :: ps.map (· + m)).map (· + 1) := by
      simp only [List.map_cons, List.map_map]; congr 1
    have hps' : ∀ b ∈ ps.map (· + m), 1 ≤ b := fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := hps a ha; omega
    rw [hmap, subwordGF_map_add_one (by omega) hps' w]
    change Ring.inverse (1 - PowerSeries.X * subwordGF ((p₀ :: ps).map (· + m)) w) = _
    rw [ih, unwindCF_succ, map_one, one_mul]

/-- Unwound Table 1 continuant quotient formula for `subwordGF ((p₀ :: ps).map (· + (k + 1))) w`.
-/
theorem subwordGF_map_add_succ_eq_div {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (k : ℕ) (w : A) :
    subwordGF ((p₀ :: ps).map (· + (k + 1))) w =
      unwoundNum (fun _ ↦ 1) (k + 1) (subwordGF (p₀ :: ps) w) *
        Ring.inverse (unwoundDen (fun _ ↦ 1) (k + 1) (subwordGF (p₀ :: ps) w)) := by
  rw [subwordGF_map_add hp₀ hps (k + 1) w, unwindCF_succ_eq_div]

/-- Expressing `unwoundDen (fun _ ↦ 1) (k + 1) T` in terms of `unweightedKPoly`. -/
theorem unwoundDen_const_one_succ {A : Type*} [CommRing A] (k : ℕ) (T : A⟦X⟧) :
    unwoundDen (fun _ ↦ (1 : A)) (k + 1) T =
      (unweightedKPoly A k).toPowerSeries -
        PowerSeries.X * T * (unweightedKPoly A (k - 1)).toPowerSeries := by
  rw [unwoundDen_def, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, map_one, one_mul,
    tableK_natCast, ← toPowerSeries_unweightedKPoly]
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, tableK_natCast,
      ← toPowerSeries_unweightedKPoly]; rfl

/-- Expressing `unwoundNum (fun _ ↦ 1) (k + 2) T` in terms of `unweightedKPoly`. -/
theorem unwoundNum_const_one_succ_succ {A : Type*} [CommRing A] (k : ℕ) (T : A⟦X⟧) :
    unwoundNum (fun _ ↦ (1 : A)) (k + 2) T =
      (unweightedKPoly A k).toPowerSeries -
        PowerSeries.X * T * (unweightedKPoly A (k - 1)).toPowerSeries := by
  rw [unwoundNum_def, show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega, map_one, one_mul,
    tableH_natCast, tableHNat_one_succ, ← toPowerSeries_unweightedKPoly]
  cases k with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 + 2 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by omega, tableH_natCast,
      tableHNat_one_succ, ← toPowerSeries_unweightedKPoly]; rfl

/-- Explicit `unweightedKPoly` quotient formula for shifts by `k + 2 ≥ 2`. -/
theorem subwordGF_map_add_succ_succ_eq_div {A : Type*} [CommRing A] {p₀ : ℕ} {ps : List ℕ}
    (hp₀ : 1 ≤ p₀) (hps : ∀ b ∈ ps, 1 ≤ b) (k : ℕ) (w : A) :
    subwordGF ((p₀ :: ps).map (· + (k + 2))) w =
      ((unweightedKPoly A k).toPowerSeries -
          PowerSeries.X * subwordGF (p₀ :: ps) w * (unweightedKPoly A (k - 1)).toPowerSeries) *
        Ring.inverse ((unweightedKPoly A (k + 1)).toPowerSeries -
          PowerSeries.X * subwordGF (p₀ :: ps) w * (unweightedKPoly A k).toPowerSeries) := by
  rw [subwordGF_map_add_succ_eq_div hp₀ hps (k + 1) w, unwoundNum_const_one_succ_succ,
    unwoundDen_const_one_succ]; simp

/-- Consecutive-pair formula `F_{m-1,m}(z, w) = unwindCF (fun _ ↦ 1) (m - 2) F_{12}(z, w)`. -/
theorem subwordGF_consec_pair_eq {A : Type*} [CommRing A] {m : ℕ} (hm : 2 ≤ m) (w : A) :
    subwordGF [m - 1, m] w = unwindCF (fun _ ↦ 1) (m - 2) (subwordGF [1, 2] w) := by
  have hmap : [m - 1, m] = [1, 2].map (· + (m - 2)) := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    constructor <;> omega
  rw [hmap]; exact subwordGF_map_add (le_refl 1) (fun b hb ↦ by simp at hb; omega) (m - 2) w

/-- Generating function `F_{23}(z, w) = (1 - z F_{12}(z, w))⁻¹` (Section 3). -/
theorem subwordGF_two_three_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [2, 3] w = Ring.inverse (1 - PowerSeries.X * subwordGF [1, 2] w) := by
  have hmap : [2, 3] = [1, 2].map (· + 1) := rfl; rw [hmap]
  exact subwordGF_map_add_one (le_refl 1) (fun b hb ↦ by simp at hb; omega) w

/-- Generating function `F_{34}(z, w) = (1 - z F_{23}(z, w))⁻¹` (Section 3). -/
theorem subwordGF_three_four_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [3, 4] w = Ring.inverse (1 - PowerSeries.X * subwordGF [2, 3] w) := by
  have hmap : [3, 4] = [2, 3].map (· + 1) := rfl; rw [hmap]
  exact subwordGF_map_add_one (by omega) (fun b hb ↦ by simp at hb; omega) w

/-- Generating function `F_{234}(z, w) = (1 - z F_{123}(z, w))⁻¹` (Section 3). -/
theorem subwordGF_two_three_four_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [2, 3, 4] w = Ring.inverse (1 - PowerSeries.X * subwordGF [1, 2, 3] w) := by
  have hmap : [2, 3, 4] = [1, 2, 3].map (· + 1) := rfl; rw [hmap]
  exact subwordGF_map_add_one (le_refl 1) (fun b hb ↦ by simp at hb; omega) w

/-! ### Prefix subwords `F_{12…h}` and explicit formulas -/

/-- Generating series of Catalan words starting with the prefix `12…k`. -/
noncomputable def prefixCatalanGF (A : Type*) [CommRing A] (k : ℕ) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ u : CatalanWord n, if prefixWord k <+: u.letters then (1 : A) else 0

theorem prefixCatalanGF_def (A : Type*) [CommRing A] (k : ℕ) :
    prefixCatalanGF A k = PowerSeries.mk fun n ↦
      ∑ u : CatalanWord n, if prefixWord k <+: u.letters then (1 : A) else 0 := by
  unfold prefixCatalanGF; rfl

@[simp]
theorem coeff_prefixCatalanGF (A : Type*) [CommRing A] (k n : ℕ) :
    PowerSeries.coeff n (prefixCatalanGF A k) =
      ∑ u : CatalanWord n, if prefixWord k <+: u.letters then (1 : A) else 0 :=
  PowerSeries.coeff_mk n _

private lemma prefixWord_firstReturn_iff {n : ℕ} {x : Finset.antidiagonal n}
    (s : CatalanWord x.1.1) (t : CatalanWord x.1.2) (k : ℕ) :
    prefixWord (k + 1) <+: ((1 :: s.letters.map (· + 1)) ++ t.letters) ↔
      prefixWord k <+: s.letters := by
  have hps : ∀ b ∈ (prefixWord k).map (· + 1), 2 ≤ b := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩; have := (mem_prefixWord.mp ha).1; omega
  simp only [prefixWord_succ, List.cons_append, List.cons_prefix_cons, true_and,
    prefix_append_of_ge_two hps t.head_eq_one]
  exact prefix_map_add_one_iff (prefixWord k) s.letters

/-- Closed form for Catalan words starting with `12…k`: `z^k C(z)^{k+1}` (Section 3). -/
theorem prefixCatalanGF_eq {A : Type*} [CommRing A] (k : ℕ) :
    prefixCatalanGF A k = PowerSeries.X ^ k * catalanGF A ^ (k + 1) := by
  induction k with
  | zero =>
    ext n; simp only [pow_zero, zero_add, pow_one, one_mul, coeff_prefixCatalanGF, coeff_catalanGF]
    simp [card_catalanWord]
  | succ k ih =>
    have hrec : prefixCatalanGF A (k + 1) =
        PowerSeries.X * (prefixCatalanGF A k * catalanGF A) := by
      ext n; cases n with
      | zero =>
        rw [coeff_prefixCatalanGF, PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hnil : ∑ u : CatalanWord 0,
            (if prefixWord (k + 1) <+: u.letters then (1 : A) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            rw [List.length_eq_zero_iff.mp u.length_eq]
            simp [prefixWord_ne_nil (Nat.succ_pos k)]
        simp [hnil]
      | succ n =>
        rw [coeff_prefixCatalanGF, PowerSeries.coeff_succ_X_mul]
        refine sum_catalanWord_succ_eq_coeff_mul n _ _ _ _ (fun _ ↦ (1 : A))
          (coeff_prefixCatalanGF A k) (fun _ ↦ by simp [coeff_catalanGF, card_catalanWord]) ?_
        intro _ s t
        simp only [firstReturnEquiv_symm_letters, prefixWord_firstReturn_iff s t k, mul_one]
    rw [hrec, ih]; ring

/-- Telescoping identity `∑_{k=1}^{h-1} z^k C(z)^{k-1} + z^h C(z)^h = z C(z)` for `h ≥ 1`. -/
theorem sum_X_pow_mul_catalanGF_add_eq {A : Type*} [CommRing A] (h : ℕ) (hh : 1 ≤ h) :
    (∑ k ∈ Finset.Ico 1 h, PowerSeries.X ^ k * catalanGF A ^ (k - 1)) +
        PowerSeries.X ^ h * catalanGF A ^ h = PowerSeries.X * catalanGF A := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, add_assoc]
    have hpow : catalanGF A ^ (m + 1) = catalanGF A ^ (m - 1) * catalanGF A ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hpow1 : catalanGF A ^ (m - 1) * catalanGF A = catalanGF A ^ m := by
      rw [← pow_succ]; congr 1; omega
    have hstep : PowerSeries.X ^ m * catalanGF A ^ (m - 1) +
        PowerSeries.X ^ (m + 1) * catalanGF A ^ (m + 1) = PowerSeries.X ^ m * catalanGF A ^ m := by
      calc _ = PowerSeries.X ^ m * catalanGF A ^ (m - 1) * (1 + PowerSeries.X * catalanGF A ^ 2) :=
              by rw [hpow, pow_succ]; ring
        _ = PowerSeries.X ^ m * (catalanGF A ^ (m - 1) * catalanGF A) := by
              rw [← catalanGF_eq_one_add_X_mul_sq A]; ring
        _ = _ := by rw [hpow1]
    rw [hstep, ih]

private lemma subwordGF_prefixWord_succ_rec {A : Type*} [CommRing A] (m : ℕ) (w : A) :
    subwordGF (prefixWord (m + 1)) w =
      1 + PowerSeries.X * ((catalanGF A + PowerSeries.C (w - 1) * prefixCatalanGF A m) *
          subwordGF (prefixWord (m + 1)) w) := by
  ext n; cases n with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
  | succ n =>
    simp only [coeff_subwordGF, map_add, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, PowerSeries.coeff_succ_X_mul]
    refine sum_catalanWord_succ_eq_coeff_mul n _ _ _
      (fun s ↦ 1 + (w - 1) * if prefixWord m <+: s.letters then (1 : A) else 0) _
      (fun _ ↦ by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, map_add, PowerSeries.coeff_C_mul,
          coeff_catalanGF A, coeff_prefixCatalanGF]; simp [card_catalanWord])
      (coeff_subwordGF (prefixWord (m + 1)) w) ?_
    intro _ s t; rw [firstReturnEquiv_symm_letters, countSubword_firstReturn_prefixWord s t m,
      pow_add]
    congr 1; split_ifs <;> ring

/-- **General `F_{12…h}` theorem** (Section 3, line 318): for all `h ≥ 1`,
`F_{12…h}(z, w) = (1 - ∑_{k=1}^{h-1} z^k C(z)^{k-1} - w z^h C(z)^h)⁻¹`. -/
theorem subwordGF_prefixWord_eq_inv {A : Type*} [CommRing A] (h : ℕ) (hh : 1 ≤ h) (w : A) :
    subwordGF (prefixWord h) w =
      Ring.inverse (1 - (∑ k ∈ Finset.Ico 1 h, PowerSeries.X ^ k * catalanGF A ^ (k - 1)) -
          PowerSeries.C w * PowerSeries.X ^ h * catalanGF A ^ h) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have hrec := subwordGF_prefixWord_succ_rec m w
  have hsum := sum_X_pow_mul_catalanGF_add_eq (A := A) (m + 1) hh
  rw [prefixCatalanGF_eq] at hrec
  have hlin : PowerSeries.X * (catalanGF A + PowerSeries.C (w - 1) *
        (PowerSeries.X ^ m * catalanGF A ^ (m + 1))) =
      (∑ k ∈ Finset.Ico 1 (m + 1), PowerSeries.X ^ k * catalanGF A ^ (k - 1)) +
        PowerSeries.C w * PowerSeries.X ^ (m + 1) * catalanGF A ^ (m + 1) := by
    calc _ = PowerSeries.X * catalanGF A +
              (PowerSeries.C w - 1) * (PowerSeries.X ^ (m + 1) * catalanGF A ^ (m + 1)) := by
            rw [map_sub, map_one, pow_succ]; ring
      _ = _ := by rw [← hsum]; ring
  apply eq_ringInverse_of_mul_eq_one
  have hprod : subwordGF (prefixWord (m + 1)) w *
      (1 - PowerSeries.X * (catalanGF A + PowerSeries.C (w - 1) *
        (PowerSeries.X ^ m * catalanGF A ^ (m + 1)))) = 1 := by
    linear_combination hrec
  rw [hlin, ← sub_sub] at hprod
  exact hprod

/-- General `F_{12…h}(z, w)` formula for `h ≥ 2` separating the leading `- z` term (line 318). -/
theorem subwordGF_prefixWord_eq_inv_of_two_le {A : Type*} [CommRing A] (h : ℕ) (hh : 2 ≤ h)
    (w : A) :
    subwordGF (prefixWord h) w =
      Ring.inverse (1 - PowerSeries.X -
          (∑ k ∈ Finset.Ico 2 h, PowerSeries.X ^ k * catalanGF A ^ (k - 1)) -
          PowerSeries.C w * PowerSeries.X ^ h * catalanGF A ^ h) := by
  rw [subwordGF_prefixWord_eq_inv h (by omega) w, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h)]
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one]; congr 1; ring

/-- Excursion identity `(1 - z - z C(z)) · C(z)^2 = 1` (Section 3, lines 260–265). -/
theorem one_sub_X_sub_X_mul_catalanGF_mul_sq (A : Type*) [CommRing A] :
    (1 - PowerSeries.X - PowerSeries.X * catalanGF A) * catalanGF A ^ 2 = 1 := by
  linear_combination catalanGF A * catalanGF_mul_one_sub_X_mul A + catalanGF_eq_one_add_X_mul_sq A

/-- Inverse form `(1 - z - z C(z))⁻¹ = C(z)^2` unifying lines 260 and 262 of Section 3. -/
theorem inv_one_sub_X_sub_X_mul_catalanGF (A : Type*) [CommRing A] :
    Ring.inverse (1 - PowerSeries.X - PowerSeries.X * catalanGF A) = catalanGF A ^ 2 := by
  have h := one_sub_X_sub_X_mul_catalanGF_mul_sq A
  rw [mul_comm] at h; exact (eq_ringInverse_of_mul_eq_one h).symm

/-- Explicit `C(z)`-power formula `F_{12}(z, w) = (1 - z - w z^2 C(z)^2)⁻¹` (Section 3). -/
theorem subwordGF_one_two_eq_pow {A : Type*} [CommRing A] (w : A) :
    subwordGF [1, 2] w =
      Ring.inverse (1 - PowerSeries.X - PowerSeries.C w * PowerSeries.X ^ 2 * catalanGF A ^ 2) := by
  rw [← prefixWord_two, subwordGF_prefixWord_eq_inv_of_two_le 2 (le_refl 2) w]; simp

/-- Continued-fraction formula `F_{12}(z, w) = (1 - z - w z^2 (1 - z - z C(z))⁻¹)⁻¹` (line 265). -/
theorem subwordGF_one_two_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [1, 2] w =
      Ring.inverse (1 - PowerSeries.X - PowerSeries.C w * PowerSeries.X ^ 2 *
        Ring.inverse (1 - PowerSeries.X - PowerSeries.X * catalanGF A)) := by
  rw [inv_one_sub_X_sub_X_mul_catalanGF, subwordGF_one_two_eq_pow]

/-- Explicit formula `F_{123}(z, w) = (1 - z - z^2 C(z) - w z^3 C(z)^3)⁻¹` (Section 3, line 300). -/
theorem subwordGF_one_two_three_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [1, 2, 3] w =
      Ring.inverse (1 - PowerSeries.X - PowerSeries.X ^ 2 * catalanGF A -
        PowerSeries.C w * PowerSeries.X ^ 3 * catalanGF A ^ 3) := by
  rw [← prefixWord_three, subwordGF_prefixWord_eq_inv_of_two_le 3 (by omega) w]
  rw [show (Finset.Ico 2 3 : Finset ℕ) = {2} by decide]; simp

/-- Explicit formula
`F_{1234}(z, w) = (1 - z - z^2 C(z) - z^3 C(z)^2 - w z^4 C(z)^4)⁻¹` (Section 3, line 313). -/
theorem subwordGF_one_two_three_four_eq {A : Type*} [CommRing A] (w : A) :
    subwordGF [1, 2, 3, 4] w =
      Ring.inverse (1 - PowerSeries.X - PowerSeries.X ^ 2 * catalanGF A -
        PowerSeries.X ^ 3 * catalanGF A ^ 2 -
        PowerSeries.C w * PowerSeries.X ^ 4 * catalanGF A ^ 4) := by
  rw [← prefixWord_four, subwordGF_prefixWord_eq_inv_of_two_le 4 (by omega) w]
  rw [show (Finset.Ico 2 4 : Finset ℕ) = {2, 3} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, pow_one]; congr 1; ring

/-- Line 263 prose-typo discrepancy: `(z + z w (z + z C(z))^*)^*` omits `z^2`, giving `[z^1] = 1 + w
≠ 1 = [z^1] F_{12}(z, w)` whenever `w ≠ 0`. -/
theorem prose_F12_omitted_sq_ne {A : Type*} [CommRing A] {w : A} (hw : w ≠ 0) :
    Ring.inverse (1 - PowerSeries.X - PowerSeries.C w * PowerSeries.X *
        Ring.inverse (1 - PowerSeries.X - PowerSeries.X * catalanGF A)) ≠
      subwordGF [1, 2] w := by
  intro heq
  let D : A⟦X⟧ := 1 - PowerSeries.X - PowerSeries.C w * PowerSeries.X * catalanGF A ^ 2
  have hD : Ring.inverse (1 - PowerSeries.X - PowerSeries.C w * PowerSeries.X *
      Ring.inverse (1 - PowerSeries.X - PowerSeries.X * catalanGF A)) = Ring.inverse D := by
    rw [inv_one_sub_X_sub_X_mul_catalanGF]
  have hmul : Ring.inverse D * D = 1 :=
    Ring.inverse_mul_cancel D (by rw [PowerSeries.isUnit_iff_constantCoeff]; simp [D])
  have hc0 : PowerSeries.coeff 0 (Ring.inverse D) = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    simp only [map_mul, map_one, show PowerSeries.constantCoeff D = 1 by simp [D], mul_one] at h0
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  have hant : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [PowerSeries.coeff_mul, hant, Finset.sum_pair (by decide)] at hc1
  have hDc1 : PowerSeries.coeff 1 D = -1 - w := by
    have h1mul : PowerSeries.coeff 1 (PowerSeries.C w * PowerSeries.X * catalanGF A ^ 2) = w := by
      rw [show PowerSeries.C w * PowerSeries.X * catalanGF A ^ 2 =
          PowerSeries.X * (PowerSeries.C w * catalanGF A ^ 2) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
    simp only [D, map_sub, PowerSeries.coeff_one, Nat.one_ne_zero, ↓reduceIte,
      PowerSeries.coeff_X, h1mul]; ring
  simp only [hc0, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    show PowerSeries.constantCoeff D = 1 by simp [D], mul_one, hDc1, PowerSeries.coeff_one,
    Nat.one_ne_zero, ↓reduceIte] at hc1
  have hRHS : PowerSeries.coeff 1 (subwordGF [1, 2] w) = 1 := by
    rw [coeff_subwordGF]
    have hcard : ∀ u : CatalanWord 1, countSubword [1, 2] u.letters = 0 := fun u ↦ by
      cases hu : u.letters with
      | nil => simp
      | cons _ rest =>
        have hlen := u.length_eq; rw [hu, List.length_cons] at hlen
        have : rest = [] := List.length_eq_zero_iff.mp (by omega); subst this
        rw [countSubword_cons]; simp
    simp [hcard, card_catalanWord, catalan_one]
  have hcoeff := congrArg (PowerSeries.coeff 1) (hD.symm.trans heq)
  rw [show PowerSeries.coeff 1 (Ring.inverse D) = 1 + w by linear_combination hc1, hRHS] at hcoeff
  exact hw (by linear_combination hcoeff)

end Papers.arxiv_2603_23378
