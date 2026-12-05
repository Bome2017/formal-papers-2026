module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Wang, Qingrui Yin, Aifa Wang, "The
   strong nonfinite basis property of $S_7$", arXiv:2610.13980,
   https://arxiv.org/abs/2610.13980. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13980.SemilinearFiber

/-!
# Single-Draw Probability Lower Bound for Full Semigroup Product Realization

Formalization of Lemma 4.2 of Lili Wang,
Qingrui Yin, and Aifa Wang, *The strong nonfinite basis property of $S_7$* (`arXiv:2610.13980`),
proving that a two-stage random subset `sampleSubsetPMF` of `[N]` realizes the full product of any
assignment `ν : Fin N → S` into a finite semigroup `S` with probability at least
`semilinearProbConst S k * (N : ℝ) ^ (-semilinearC S)`.

## Main declarations

- `semilinearL`, `semilinearL_def`, `semilinearK`, `semilinearK_def`, `semilinearC`,
  `semilinearC_def`, `semilinearProbConst`, `semilinearProbConst_def`, `semilinearProbConst_pos`:
  size-interval, decay-exponent, and prefactor constants for the probability lower bound.
- `one_le_of_four_mul_semilinearL_mul_semilinearK`, `semilinearK_le_of_four_mul`: elementary
  threshold inequalities deduced from `4 * L * K ≤ N`.
- `pow_le_two_pow_mul_descFactorial`, `toOuterMeasure_ne_top`: combinatorial and `PMF` outer-measure
  auxiliary bounds reused in intersection estimates.
- `realizesFullProduct_prob_ge`: single-draw polynomial probability lower bound
  `semilinearProbConst S k * N ^ (-C)`.

## Source correspondence

- Specification file: `S7-strong-nonfinite-basis.tex`
- `\label{lem:probability}`, `\label{eq:hypergeometric}` (lines 522–601): `semilinearL`,
  `semilinearK`,
  `semilinearC`, `semilinearProbConst`, `realizesFullProduct_prob_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_13980

universe u

open scoped BigOperators Pointwise ENNReal

/-! ### Single-Draw Probability Lower Bound -/

section ProbabilityLowerBound

/-- Size-interval shift parameter `L = k + B` for the single-draw probability lower bound. -/
noncomputable def semilinearL (S : Type u) [Semigroup S] [Finite S] (k : ℕ) : ℕ :=
  k + semilinearBound S

/-- Definitional unfolding of `semilinearL`. -/
theorem semilinearL_def (S : Type u) [Semigroup S] [Finite S] (k : ℕ) :
    semilinearL S k = k + semilinearBound S := rfl

/-- Upper subset-size parameter `K = k + 2 * B` for the single-draw probability lower bound. -/
noncomputable def semilinearK (S : Type u) [Semigroup S] [Finite S] (k : ℕ) : ℕ :=
  k + 2 * semilinearBound S

/-- Definitional unfolding of `semilinearK`. -/
theorem semilinearK_def (S : Type u) [Semigroup S] [Finite S] (k : ℕ) :
    semilinearK S k = k + 2 * semilinearBound S := rfl

/-- Polynomial decay exponent `C = |S| * B` in the single-draw probability lower bound. -/
noncomputable def semilinearC (S : Type u) [Semigroup S] [Finite S] : ℕ :=
  Nat.card S * semilinearBound S

/-- Definitional unfolding of `semilinearC`. -/
theorem semilinearC_def (S : Type u) [Semigroup S] [Finite S] :
    semilinearC S = Nat.card S * semilinearBound S := rfl

/-- Prefactor `c = ((2B + 1)(4L)^K (K!)^r)⁻¹` in the single-draw probability lower bound. -/
noncomputable def semilinearProbConst (S : Type u) [Semigroup S] [Finite S] (k : ℕ) : ℝ :=
  1 / ((2 * (semilinearBound S : ℝ) + 1) *
    (4 * (semilinearL S k : ℝ)) ^ semilinearK S k *
    ((Nat.factorial (semilinearK S k) : ℝ)) ^ Nat.card S)

/-- Definitional unfolding of `semilinearProbConst`. -/
theorem semilinearProbConst_def (S : Type u) [Semigroup S] [Finite S] (k : ℕ) :
    semilinearProbConst S k =
      1 / ((2 * (semilinearBound S : ℝ) + 1) *
        (4 * (semilinearL S k : ℝ)) ^ semilinearK S k *
        ((Nat.factorial (semilinearK S k) : ℝ)) ^ Nat.card S) := rfl

/-- Positivity of `semilinearProbConst S k` whenever `1 ≤ k`. -/
theorem semilinearProbConst_pos {S : Type u} [Semigroup S] [Finite S] {k : ℕ} (hk : 1 ≤ k) :
    0 < semilinearProbConst S k := by
  rw [semilinearProbConst_def, semilinearL_def]
  have hB := one_le_semilinearBound S
  have hL : 0 < (k + semilinearBound S : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ k + semilinearBound S)
  have hfact : 0 < (Nat.factorial (semilinearK S k) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- From `4 * L * K ≤ N` and `1 ≤ k`, deduce `1 ≤ N`. -/
theorem one_le_of_four_mul_semilinearL_mul_semilinearK {S : Type u} [Semigroup S] [Finite S]
    {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N) : 1 ≤ N := by
  have hB := one_le_semilinearBound S; rw [semilinearL_def, semilinearK_def] at hN; nlinarith

/-- From `4 * L * K ≤ N` and `1 ≤ k`, deduce `k + 2 * semilinearBound S ≤ N`. -/
theorem semilinearK_le_of_four_mul {S : Type u} [Semigroup S] [Finite S]
    {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N) :
    k + 2 * semilinearBound S ≤ N := by
  have hB := one_le_semilinearBound S; rw [semilinearL_def, semilinearK_def] at hN; nlinarith

/-- Descending factorial lower bound: whenever `2 * m ≤ n`, `n ^ m ≤ 2 ^ m * n.descFactorial m`. -/
theorem pow_le_two_pow_mul_descFactorial :
    ∀ {n m : ℕ}, 2 * m ≤ n → n ^ m ≤ 2 ^ m * n.descFactorial m
  | _, 0, _ => by simp
  | n, m + 1, hm => by
    have ih := pow_le_two_pow_mul_descFactorial (n := n) (m := m) (by omega)
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    calc n ^ m * n ≤ (2 ^ m * n.descFactorial m) * (2 * (n - m)) := Nat.mul_le_mul ih (by omega)
      _ = 2 ^ m * 2 * ((n - m) * n.descFactorial m) := by ring

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k :=
  calc n.choose k ≤ Nat.factorial k * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma parikhVec_map_of_nodup {S : Type*} {N : ℕ} [DecidableEq S] (ν : Fin N → S)
    {l : List (Fin N)} (hl : l.Nodup) (x : S) :
    parikhVec (l.map ν) x = (l.toFinset.filter (fun i ↦ ν i = x)).card := by
  rw [parikhVec_eq_countVec, List.countVec_apply, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
  congr 1; ext i; simp [beq_iff_eq]

private lemma card_exact_fiber_subsets {S : Type*} [Finite S] [DecidableEq S] {N : ℕ}
    (ν : Fin N → S) (M : S → ℕ) :
    let _ := Fintype.ofFinite S
    (Finset.univ.filter fun E : Finset (Fin N) ↦
      ∀ x : S, (E.filter (fun i ↦ ν i = x)).card = M x).card =
      ∏ x : S, (parikhVec ((List.finRange N).map ν) x).choose (M x) := by
  let _ := Fintype.ofFinite S
  let G := Finset.univ.filter fun E : Finset (Fin N) ↦
    ∀ x : S, (E.filter (fun i ↦ ν i = x)).card = M x
  let P (x : S) := (Finset.univ.filter (fun i : Fin N ↦ ν i = x)).powersetCard (M x)
  have hfilter : ∀ (f : ∀ x : S, P x) (x : S),
      (Finset.univ.biUnion (fun y ↦ (f y).1)).filter (fun i ↦ ν i = x) = (f x).1 := fun f x ↦ by
    ext i; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨y, hy⟩, hix⟩ ↦ ?_, fun hi ↦
      ⟨⟨x, hi⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f x).2).1 hi)).2⟩⟩
    have hiy := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f y).2).1 hy)).2
    have hyx : y = x := hiy.symm.trans hix; subst hyx; exact hy
  let e : G ≃ ∀ x : S, P x :=
    { toFun := fun E x ↦ ⟨E.1.filter (fun i ↦ ν i = x), Finset.mem_powersetCard.mpr
        ⟨fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
         (Finset.mem_filter.mp E.2).2 x⟩⟩
      invFun := fun f ↦ ⟨Finset.univ.biUnion (fun x ↦ (f x).1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun x ↦ by
          rw [hfilter f x]; exact (Finset.mem_powersetCard.mp (f x).2).2⟩⟩
      left_inv := fun E ↦ Subtype.ext (by ext i; simp)
      right_inv := fun f ↦ funext fun x ↦ Subtype.ext (hfilter f x) }
  change G.card = _; rw [← Fintype.card_coe G, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun x _ ↦ by
    rw [Fintype.card_coe (P x), Finset.card_powersetCard,
      parikhVec_map_of_nodup ν (List.nodup_finRange N) x]
    congr 2; ext i; simp

private lemma exists_rounded_count_vec {S : Type u} [Semigroup S] [Finite S]
    {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N) (ν : Fin N → S) :
    let _ := Fintype.ofFinite S
    let hN1 := one_le_of_four_mul_semilinearL_mul_semilinearK hk hN
    let b := AddIdempSemiring.listProd ((List.finRange N).map ν)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega)
    let Nvec := parikhVec ((List.finRange N).map ν)
    ∃ M : S → ℕ, M ∈ parikhImage b ∧ (∀ x : S, M x ≤ Nvec x) ∧
      k ≤ (∑ x : S, M x) ∧ (∑ x : S, M x) ≤ semilinearK S k ∧
      (∀ x : S, (M x : ℝ) ≤ ((semilinearL S k : ℝ) / (N : ℝ)) * (Nvec x : ℝ) +
        (semilinearBound S : ℝ)) := by
  let _ := Fintype.ofFinite S
  let L := semilinearL S k; let K := semilinearK S k; let B := semilinearBound S
  have hB := one_le_semilinearBound S
  have hN1 := one_le_of_four_mul_semilinearL_mul_semilinearK hk hN
  have hL1 : 1 ≤ L := by dsimp [L]; rw [semilinearL_def]; omega
  have hK1 : 1 ≤ K := by dsimp [K]; rw [semilinearK_def]; omega
  let u₀ := (List.finRange N).map ν
  have hu₀ : u₀ ≠ [] := fun h ↦ by have := congrArg List.length h; simp [u₀] at this; omega
  let b := AddIdempSemiring.listProd u₀ hu₀; let Nvec := parikhVec u₀
  have hNvec_mem : Nvec ∈ parikhImage b :=
    ⟨u₀, (mem_semigroupFiber_iff_exists_listProd b u₀).mpr ⟨hu₀, rfl⟩, rfl⟩
  obtain ⟨Cset, hCeq, hCbound⟩ := semilinearBound_spec S b
  rw [hCeq] at hNvec_mem
  simp only [Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add, exists_prop] at hNvec_mem
  obtain ⟨p, hpC, y, hy, hNvec_eq⟩ := hNvec_mem
  obtain ⟨n, -, rfl⟩ := AddSubmonoid.mem_closure_finset.mp hy
  let α : ℝ := (L : ℝ) / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hα_le : α ≤ 1 :=
    (div_le_one hN_pos).mpr (by exact_mod_cast le_trans (by nlinarith : L ≤ 4 * L * K) hN)
  let m : (S → ℕ) → ℕ := fun v ↦ if v ∈ p.2 then Nat.floor (α * (n v : ℝ)) else 0
  let M : S → ℕ := p.1 + ∑ v ∈ p.2, m v • v
  have hm_le : ∀ v ∈ p.2, m v ≤ n v := fun v hv ↦ by
    dsimp only [m]; rw [ite_eq_left hv]
    have hlt : α * (n v : ℝ) < ((n v).succ : ℝ) := by
      have hn0 : 0 ≤ (n v : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_succ]; nlinarith [div_pos hL_pos hN_pos]
    exact Nat.le_of_lt_succ
      ((Nat.floor_lt (mul_nonneg (div_pos hL_pos hN_pos).le (Nat.cast_nonneg _))).mpr hlt)
  have herr_x : ∀ x : S,
      |(M x : ℝ) - α * (Nvec x : ℝ)| ≤ (p.1 x : ℝ) + ∑ v ∈ p.2, (v x : ℝ) := fun x ↦ by
    have hNx : (Nvec x : ℝ) = (p.1 x : ℝ) + ∑ v ∈ p.2, (n v : ℝ) * (v x : ℝ) := by
      rw [← hNvec_eq]; simp [Pi.add_apply, Finset.sum_apply]
    have hMx : (M x : ℝ) = (p.1 x : ℝ) + ∑ v ∈ p.2, (m v : ℝ) * (v x : ℝ) := by
      simp [M, Pi.add_apply, Finset.sum_apply]
    have hsub : (∑ v ∈ p.2, (m v : ℝ) * (v x : ℝ)) - ∑ v ∈ p.2, α * ((n v : ℝ) * (v x : ℝ)) =
        ∑ v ∈ p.2, ((m v : ℝ) - α * (n v : ℝ)) * (v x : ℝ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [show (M x : ℝ) - α * (Nvec x : ℝ) = (1 - α) * (p.1 x : ℝ) +
        ∑ v ∈ p.2, ((m v : ℝ) - α * (n v : ℝ)) * (v x : ℝ) by
      rw [hMx, hNx, mul_add, Finset.mul_sum]; linarith [hsub]]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) (Nat.cast_nonneg _))]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [(div_pos hL_pos hN_pos).le])
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v hv ↦ ?_)
      have hv_abs : |(v x : ℝ)| = (v x : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      dsimp only [m]; rw [ite_eq_left hv, abs_mul, hv_abs]
      have hnn : 0 ≤ α * (n v : ℝ) := mul_nonneg (div_pos hL_pos hN_pos).le (Nat.cast_nonneg _)
      have hfl1 := Nat.floor_le hnn; have hfl2 := Nat.lt_floor_add_one (α * (n v : ℝ))
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have herr_sum : ∑ x : S, |(M x : ℝ) - α * (Nvec x : ℝ)| ≤ (B : ℝ) := by
    have h1 : (∑ x : S, ((p.1 x : ℝ) + ∑ v ∈ p.2, (v x : ℝ))) =
        ((vecL1Norm p.1 + ∑ v ∈ p.2, vecL1Norm v : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]; simp only [vecL1Norm_eq_sum]; push_cast; rfl
    exact le_trans (Finset.sum_le_sum fun x _ ↦ herr_x x) (h1 ▸ by exact_mod_cast hCbound p hpC)
  have hsum_αN : ∑ x : S, α * (Nvec x : ℝ) = (L : ℝ) := by
    have hlen : ∑ x : S, Nvec x = N := by simpa [u₀, vecL1Norm_eq_sum] using vecL1Norm_parikhVec u₀
    rw [← Finset.mul_sum, show (∑ x : S, (Nvec x : ℝ)) = (N : ℝ) from by exact_mod_cast hlen]
    simp [α, hN_pos.ne']
  have hs_diff : |((∑ x : S, M x : ℕ) : ℝ) - (L : ℝ)| ≤ (B : ℝ) := by
    have hsub : ((∑ x : S, M x : ℕ) : ℝ) - (L : ℝ) = ∑ x : S, ((M x : ℝ) - α * (Nvec x : ℝ)) := by
      push_cast; rw [← hsum_αN, Finset.sum_sub_distrib]
    exact (congrArg abs hsub).trans_le (le_trans (Finset.abs_sum_le_sum_abs _ _) herr_sum)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs_diff
  have hL_real : (L : ℝ) = (k : ℝ) + (B : ℝ) := by exact_mod_cast semilinearL_def S k
  have hK_real : (K : ℝ) = (k : ℝ) + 2 * (B : ℝ) := by exact_mod_cast semilinearK_def S k
  refine ⟨M, ?_, fun x ↦ ?_, by exact_mod_cast (by linarith : (k : ℝ) ≤ ((∑ x : S, M x : ℕ) : ℝ)),
    by exact_mod_cast (by linarith : ((∑ x : S, M x : ℕ) : ℝ) ≤ (K : ℝ)), fun x ↦ ?_⟩
  · rw [hCeq]
    exact Set.mem_iUnion₂.mpr ⟨p, hpC, Set.mem_vadd_set.mpr ⟨∑ v ∈ p.2, m v • v,
      AddSubmonoid.mem_closure_finset.mpr
        ⟨m, fun v hv ↦ by by_contra h2; exact hv (ite_eq_right h2), rfl⟩, rfl⟩⟩
  · change M x ≤ Nvec x; rw [← hNvec_eq]
    simp only [M, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_le_add_left
      (Finset.sum_le_sum fun v hv ↦ Nat.mul_le_mul_right (v x) (hm_le v hv)) (p.1 x)
  · linarith [le_abs_self ((M x : ℝ) - α * (Nvec x : ℝ)),
      Finset.single_le_sum (f := fun y : S ↦ |(M y : ℝ) - α * (Nvec y : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x), herr_sum]

/-- The outer measure of any set under a `PMF` is finite (`≠ ⊤`). -/
theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (A : Set α) :
    p.toOuterMeasure A ≠ ⊤ := by
  have h1 : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  exact ne_of_lt (lt_of_le_of_lt (p.toOuterMeasure.mono (Set.subset_univ A))
    (by rw [show p.toOuterMeasure.measureOf Set.univ = 1 from h1]; exact ENNReal.one_lt_top))

private lemma prod_choose_lower_bound {S : Type u} [Semigroup S] [Finite S]
    {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N)
    (Nvec M : S → ℕ) (hM_le : ∀ x : S, M x ≤ Nvec x)
    (hsK : let _ := Fintype.ofFinite S; ∑ x : S, M x ≤ semilinearK S k)
    (hx_upper : ∀ x : S, (M x : ℝ) ≤
      ((semilinearL S k : ℝ) / (N : ℝ)) * (Nvec x : ℝ) + (semilinearBound S : ℝ)) :
    let _ := Fintype.ofFinite S
    let L := semilinearL S k; let K := semilinearK S k; let C := semilinearC S
    ((N : ℝ) ^ (∑ x : S, M x)) /
        ((4 * (L : ℝ)) ^ K * ((Nat.factorial K : ℝ)) ^ Nat.card S * (N : ℝ) ^ C) ≤
      ∏ x : S, ((Nvec x).choose (M x) : ℝ) := by
  classical
  let _ := Fintype.ofFinite S
  let L := semilinearL S k; let K := semilinearK S k
  let B := semilinearBound S; let C := semilinearC S; let s := ∑ x : S, M x
  have hN1 := one_le_of_four_mul_semilinearL_mul_semilinearK hk hN
  have hL1 : 1 ≤ L := by dsimp [L]; rw [semilinearL_def]; omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  let rare := Finset.univ.filter fun x : S ↦ 2 * L * Nvec x < N
  let nonrare := Finset.univ.filter fun x : S ↦ ¬ 2 * L * Nvec x < N
  let d := ∑ x ∈ rare, M x; let mnr := ∑ x ∈ nonrare, M x
  have hsum_split : d + mnr = s := Finset.sum_filter_add_sum_filter_not Finset.univ _ M
  have hrare_bound : ∀ x ∈ rare, M x ≤ B := fun x hx ↦ by
    have hr_real : 2 * (L : ℝ) * (Nvec x : ℝ) < N := by exact_mod_cast (Finset.mem_filter.mp hx).2
    have hdiv : ((L : ℝ) / N) * (Nvec x : ℝ) < 1 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hMx : (M x : ℝ) < (B : ℝ) + 1 / 2 := lt_of_le_of_lt (hx_upper x) (by linarith)
    by_contra hnot
    exact absurd (by exact_mod_cast (by omega : B + 1 ≤ M x) : (B : ℝ) + 1 ≤ M x) (by linarith)
  have hd_le_C : d ≤ C := by
    have h1 : d ≤ rare.card * B := by simpa using Finset.sum_le_sum hrare_bound
    have h2 : rare.card ≤ Nat.card S := by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_filter_le _ _
    have hC : C = Nat.card S * B := semilinearC_def S; nlinarith
  have hnonrare_card : nonrare.card ≤ Nat.card S := by
    rw [Nat.card_eq_fintype_card]; exact Finset.card_filter_le _ _
  have hnonrare_lb : ∀ x ∈ nonrare,
      (N : ℝ) ^ (M x) / ((4 * (L : ℝ)) ^ (M x) * (Nat.factorial K : ℝ)) ≤
        ((Nvec x).choose (M x) : ℝ) := fun x hx ↦ by
    have hnr : N ≤ 2 * L * Nvec x := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
    have h2K : 2 * K ≤ Nvec x := Nat.le_of_mul_le_mul_left
      (calc 2 * L * (2 * K) = 4 * L * K := by ring
        _ ≤ N := hN
        _ ≤ 2 * L * Nvec x := hnr) (by positivity)
    have hMx_le_K : M x ≤ K :=
      le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)) hsK
    have hdesc := pow_le_two_pow_mul_descFactorial (le_trans (Nat.mul_le_mul_left 2 hMx_le_K) h2K)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
    refine div_le_of_le_mul₀ (by positivity) (by positivity) (calc (N : ℝ) ^ (M x)
      _ ≤ (2 * (L : ℝ) * (Nvec x : ℝ)) ^ (M x) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnr) _
      _ = (2 * (L : ℝ)) ^ (M x) * (Nvec x : ℝ) ^ (M x) := mul_pow _ _ _
      _ ≤ (2 * (L : ℝ)) ^ (M x) *
            (2 ^ (M x) * ((Nat.factorial (M x) : ℝ) * ((Nvec x).choose (M x) : ℝ))) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdesc) (by positivity)
      _ = (Nat.factorial (M x) : ℝ) *
            (((2 * (L : ℝ)) ^ (M x) * 2 ^ (M x)) * ((Nvec x).choose (M x) : ℝ)) := by ring
      _ ≤ (Nat.factorial K : ℝ) * ((4 * (L : ℝ)) ^ (M x) * ((Nvec x).choose (M x) : ℝ)) := by
          rw [← mul_pow, show 2 * (L : ℝ) * 2 = 4 * (L : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hMx_le_K)
            (by positivity)
      _ = ((Nvec x).choose (M x) : ℝ) * ((4 * (L : ℝ)) ^ (M x) * (Nat.factorial K : ℝ)) := by
          ring)
  have hrare_prod : (1 : ℝ) ≤ ∏ x ∈ rare, ((Nvec x).choose (M x) : ℝ) := by
    simpa using real_prod_le_prod rare (fun _ _ ↦ zero_le_one) fun x _ ↦
      by exact_mod_cast Nat.choose_pos (hM_le x)
  have hnonrare_prod :
      (N : ℝ) ^ mnr / ((4 * (L : ℝ)) ^ mnr * (Nat.factorial K : ℝ) ^ nonrare.card) ≤
        ∏ x ∈ nonrare, ((Nvec x).choose (M x) : ℝ) := by
    simpa only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, mnr] using real_prod_le_prod nonrare (fun _ _ ↦ by positivity) hnonrare_lb
  have hNs : (N : ℝ) ^ s = (N : ℝ) ^ mnr * (N : ℝ) ^ d := by rw [← pow_add, add_comm, hsum_split]
  calc (N : ℝ) ^ s / ((4 * (L : ℝ)) ^ K * (Nat.factorial K : ℝ) ^ Nat.card S * (N : ℝ) ^ C)
    _ = ((N : ℝ) ^ mnr * (N : ℝ) ^ d) /
          ((4 * (L : ℝ)) ^ K * (Nat.factorial K : ℝ) ^ Nat.card S * (N : ℝ) ^ C) := by rw [hNs]
    _ ≤ ((N : ℝ) ^ mnr * (N : ℝ) ^ d) /
          ((4 * (L : ℝ)) ^ mnr * (Nat.factorial K : ℝ) ^ nonrare.card * (N : ℝ) ^ d) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul (mul_le_mul
          (pow_le_pow_right₀ (by linarith [(by exact_mod_cast hL1 : (1 : ℝ) ≤ L)]) (by omega))
          (pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos K) hnonrare_card) (by positivity)
          (by positivity)) (pow_le_pow_right₀ (by exact_mod_cast hN1) hd_le_C)
          (by positivity) (by positivity))
    _ = 1 * ((N : ℝ) ^ mnr / ((4 * (L : ℝ)) ^ mnr * (Nat.factorial K : ℝ) ^ nonrare.card)) := by
        have hd_ne : (N : ℝ) ^ d ≠ 0 := by positivity
        field_simp [hd_ne]
    _ ≤ (∏ x ∈ rare, ((Nvec x).choose (M x) : ℝ)) *
          (∏ x ∈ nonrare, ((Nvec x).choose (M x) : ℝ)) :=
        mul_le_mul hrare_prod hnonrare_prod (by positivity) (by positivity)
    _ = ∏ x : S, ((Nvec x).choose (M x) : ℝ) := by
        change (∏ x ∈ Finset.univ.filter (fun x : S ↦ 2 * L * Nvec x < N),
            ((Nvec x).choose (M x) : ℝ)) *
          (∏ x ∈ Finset.univ.filter (fun x : S ↦ ¬ 2 * L * Nvec x < N),
            ((Nvec x).choose (M x) : ℝ)) = _
        rw [Finset.prod_filter_mul_prod_filter_not]

/-- **Single-draw probability lower bound**: for `k ≥ 1` and `N ≥ 4 * L * K`, a random subset
`E` drawn from `sampleSubsetPMF k (semilinearBound S) N _` realizes the full product of any
assignment `ν : Fin N → S` with probability at least `semilinearProbConst S k * N ^ (-C)`. -/
theorem realizesFullProduct_prob_ge {S : Type u} [Semigroup S] [Finite S]
    {k N : ℕ} (hk : 1 ≤ k) (hN : 4 * semilinearL S k * semilinearK S k ≤ N) (ν : Fin N → S) :
    semilinearProbConst S k * ((N : ℝ) ^ semilinearC S)⁻¹ ≤
      ((sampleSubsetPMF k (semilinearBound S) N
        (semilinearK_le_of_four_mul hk hN)).toOuterMeasure
          {E : Finset (Fin N) | RealizesFullProduct ν E}).toReal := by
  classical
  let _ := Fintype.ofFinite S
  let B := semilinearBound S; let L := semilinearL S k
  let K := semilinearK S k; let C := semilinearC S
  have hB := one_le_semilinearBound S
  have hN1 := one_le_of_four_mul_semilinearL_mul_semilinearK hk hN
  have hKN := semilinearK_le_of_four_mul hk hN
  obtain ⟨M, hM_mem, hM_le, hsk, hsK, hx_upper⟩ := exists_rounded_count_vec hk hN ν
  let s : ℕ := ∑ x : S, M x
  have hsK' : s ≤ k + 2 * B := by simpa [s, K, semilinearK_def] using hsK
  let G := Finset.univ.filter fun E : Finset (Fin N) ↦
    ∀ x : S, (E.filter (fun i ↦ ν i = x)).card = M x
  have hGcard_eq : ∀ E ∈ G, E.card = s := fun E hE ↦ by
    rw [Finset.card_eq_sum_card_fiberwise (t := (Finset.univ : Finset S))
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.mem_filter.mp hE).2 x
  have hGA : ∀ E ∈ G, E ∈ {E : Finset (Fin N) | RealizesFullProduct ν E} := fun E hE ↦ by
    have hparikh : parikhVec (E.toList.map ν) = M := by
      ext x; rw [parikhVec_map_of_nodup ν E.nodup_toList x]
      simpa using (Finset.mem_filter.mp hE).2 x
    exact realizesFullProduct_of_mem_parikhImage hN1 (hparikh ▸ hM_mem)
  have hreal_ge := ENNReal.toReal_mono (toOuterMeasure_ne_top (sampleSubsetPMF k B N hKN) _)
    (toOuterMeasure_sampleSubsetPMF_ge_of_subset_powersetCard hKN hsk hsK' hGA hGcard_eq)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_mul, ← div_eq_mul_inv] at hreal_ge
  have hG_eq : (G.card : ℝ) =
      ∏ x : S, ((parikhVec ((List.finRange N).map ν) x).choose (M x) : ℝ) := by
    have hnat : G.card = ∏ x : S, (parikhVec ((List.finRange N).map ν) x).choose (M x) :=
      card_exact_fiber_subsets ν M
    rw [hnat]; push_cast; rfl
  have hprod_ge := prod_choose_lower_bound hk hN (parikhVec ((List.finRange N).map ν))
    M hM_le hsK hx_upper
  have hNs_le : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast nat_choose_le_pow N s
  have hchoose_pos_r : (0 : ℝ) < N.choose s := by
    exact_mod_cast Nat.choose_pos (le_trans hsK' hKN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL_pos : (0 : ℝ) < L := by
    exact_mod_cast (by dsimp [L]; rw [semilinearL_def]; omega : 1 ≤ L)
  have hKfact_pos : (0 : ℝ) < Nat.factorial K := by exact_mod_cast Nat.factorial_pos K
  have hconst_eq : semilinearProbConst S k * ((N : ℝ) ^ C)⁻¹ =
      ((N : ℝ) ^ s / ((4 * (L : ℝ)) ^ K * (Nat.factorial K : ℝ) ^ Nat.card S * (N : ℝ) ^ C)) /
        (((2 * B + 1 : ℕ) : ℝ) * (N : ℝ) ^ s) := by
    rw [semilinearProbConst_def]; dsimp only [B, L, K, C]; push_cast
    have hNs_ne : (N : ℝ) ^ s ≠ 0 := by positivity
    field_simp [hNs_ne]
  exact le_trans (le_trans (le_of_eq hconst_eq)
    (div_le_div₀ (by positivity) hprod_ge (by positivity)
      (mul_le_mul_of_nonneg_left hNs_le (by positivity)))) (hG_eq ▸ hreal_ge)

end ProbabilityLowerBound

end Papers.arxiv_2610_13980
