module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Ulanovskii, Ilya Zlotnikov,
   "Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the
   Frame Property for Gabor Systems", arXiv:2606.31450, https://arxiv.org/abs/2606.31450v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31450.PeriodicSets
public import PaperLib.Analysis.Gabor.ZibulskiZeevi

/-!
# Single-Generator Non-Uniqueness Sets and Parity Obstructions for Gabor Frames

Formalizes Section 3.1 (Theorem 3.1, Corollary 3.2, Corollary 3.3 and its footnote) and the
Section 4 proofs of Theorem 3.1 for odd and even generators of Alexander Ulanovskii and Ilya
Zlotnikov, *"Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions
to the Frame Property for Gabor Systems"* (`arXiv:2606.31450v1`), under standard Lean axioms.

## Main declarations & source correspondence (`arxiv.tex`)

- `\label{non_uniq_approx_lattice}` (`arxiv.tex:235-244`, proved in `arxiv.tex:402-437, 480-522`):
  `thm_non_uniq_approx_lattice_odd`, `thm_non_uniq_approx_lattice_even_odd`,
  `thm_non_uniq_approx_lattice_even_even`, `thm_non_uniq_approx_lattice`.
- `\label{cor:Gabor_even_odd}` (`arxiv.tex:247-252`):
  `cor_gabor_even_odd_odd`, `cor_gabor_even_odd_even_odd`, `cor_gabor_even_odd_even_even`,
  `cor_gabor_even_odd`.
- `\label{cor:lyub_nes}` (`arxiv.tex:255-268`):
  `zakTransform_odd_neg`, `cor_lyub_nes` (unconditional Zibulski--Zeevi parity proof),
  `cor_lyub_nes_even_footnote`, `cor_lyub_nes_via_shiftInvariant` (Section 3.1 proof under scaled
  shift stability).
- Non-vacuity witnesses on `Gabor.gaussianWindow` and `oddGaussianWindow`:
  `even_gaussianWindow`, `oddGaussianWindow`, `isContWiener_oddGaussianWindow`,
  `hasStableIntegerShifts_oddGaussianWindow`, `odd_oddGaussianWindow`,
  `witness_single_generator_even`, `witness_single_generator_odd`.
-/

public section
noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2606_31450

/-! ### 1. Rank-nullity helper and Theorem 3.1 (Non-uniqueness sets for odd/even generators) -/

private lemma exists_nontrivial_ker {m n : ℕ} (hmn : m < n)
    (L : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) : ∃ a : Fin n → ℂ, a ≠ 0 ∧ L a = 0 := by
  by_contra hall; push Not at hall
  have hinj : Function.Injective L :=
    (LinearMap.ker_eq_bot (f := L)).mp (by
      rw [Submodule.eq_bot_iff]; intro a ha; by_contra hne; exact absurd ha (hall a hne))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle; omega

private lemma oddEvenFamily_add_int_mul (g : ℝ → ℂ) (k : ℕ) (j : Fin (k / 2 + 1)) (x : ℝ) (m : ℤ) :
    oddEvenFamily g k j (x + (k : ℝ) * (m : ℝ)) = oddEvenFamily g k j x := by
  simp only [oddEvenFamily_apply]; split_ifs
  · exact auxFk_add_int_mul g k x m
  · rw [show x + (k : ℝ) * (m : ℝ) - (k : ℝ) / 2 = (x - (k : ℝ) / 2) + (k : ℝ) * (m : ℝ) by ring,
      auxFk_add_int_mul]
  · rw [show x + (k : ℝ) * (m : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      show x + (k : ℝ) * (m : ℝ) - (k : ℝ) + (j.1 : ℝ) =
        (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      auxFk_add_int_mul, auxFk_add_int_mul]

private lemma oddEvenFamily_neg_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ)
    (j : Fin (k / 2 + 1)) (x : ℝ) :
    oddEvenFamily g k j (-x) = -oddEvenFamily g k j x := by
  simp only [oddEvenFamily_apply]; split_ifs
  · exact auxFk_neg_of_odd hodd k x
  · rw [show -x - (k : ℝ) / 2 = -(x + (k : ℝ) / 2) by ring, auxFk_neg_of_odd hodd]
    congr 1; rw [← auxFk_add_nat g k (x - (k : ℝ) / 2)]; congr 1; ring
  · rw [show -x - (j.1 : ℝ) = -(x + (j.1 : ℝ)) by ring,
      show -x - (k : ℝ) + (j.1 : ℝ) = -(x + (k : ℝ) - (j.1 : ℝ)) by ring,
      auxFk_neg_of_odd hodd, auxFk_neg_of_odd hodd,
      show x + (j.1 : ℝ) = (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) by ring,
      show x + (k : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) by ring,
      auxFk_add_nat, auxFk_add_nat]; ring

private lemma oddEvenFamily_neg_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ)
    (j : Fin (k / 2 + 1)) (x : ℝ) :
    oddEvenFamily g k j (-x) = oddEvenFamily g k j x := by
  simp only [oddEvenFamily_apply]; split_ifs
  · exact auxFk_neg_of_even heven k x
  · rw [show -x - (k : ℝ) / 2 = -(x + (k : ℝ) / 2) by ring, auxFk_neg_of_even heven]
    rw [← auxFk_add_nat g k (x - (k : ℝ) / 2)]; congr 1; ring
  · rw [show -x - (j.1 : ℝ) = -(x + (j.1 : ℝ)) by ring,
      show -x - (k : ℝ) + (j.1 : ℝ) = -(x + (k : ℝ) - (j.1 : ℝ)) by ring,
      auxFk_neg_of_even heven, auxFk_neg_of_even heven,
      show x + (j.1 : ℝ) = (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) by ring,
      show x + (k : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) by ring,
      auxFk_add_nat, auxFk_add_nat, add_comm]

private lemma memShiftInvariantInfty_oddEvenFamily {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {k : ℕ} (hk : 0 < k) (heven_k : Even k) (j : Fin (k / 2 + 1)) :
    Gabor.memShiftInvariantInfty g (oddEvenFamily g k j) := by
  rw [oddEvenFamily_def]; dsimp only; split_ifs with h0 hmid
  · exact memShiftInvariantInfty_auxFk hk
  · obtain ⟨d, rfl⟩ := heven_k
    have hhalf : (fun x : ℝ ↦ auxFk g (d + d) (x - ((d + d : ℕ) : ℝ) / 2)) =
        fun x : ℝ ↦ auxFk g (d + d) (x + ((-((d : ℤ)) : ℤ) : ℝ)) :=
      funext fun x ↦ by congr 1; push_cast; ring
    rw [hhalf]; exact memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxFk hk) (-d)
  · have h1 : Gabor.memShiftInvariantInfty g (fun x ↦ auxFk g k (x - (j.1 : ℝ))) := by
      simpa only [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] using
        memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxFk (g := g) hk) (-(j.1 : ℤ))
    have h2 : Gabor.memShiftInvariantInfty g (fun x ↦ auxFk g k (x - (k : ℝ) + (j.1 : ℝ))) := by
      have heq : (fun x : ℝ ↦ auxFk g k (x - (k : ℝ) + (j.1 : ℝ))) =
          fun x : ℝ ↦ auxFk g k (x + ((-(k : ℤ) + (j.1 : ℤ) : ℤ) : ℝ)) :=
        funext fun x ↦ by congr 1; push_cast; ring
      rw [heq]; exact memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxFk hk) _
    exact memShiftInvariantInfty_add hg h1 h2

private lemma oddOddFamily_add_int_mul (g : ℝ → ℂ) (k : ℕ) (j : Fin ((k + 1) / 2)) (x : ℝ)
    (m : ℤ) : oddOddFamily g k j (x + (k : ℝ) * (m : ℝ)) = oddOddFamily g k j x := by
  simp only [oddOddFamily_apply]; split_ifs
  · exact auxFk_add_int_mul g k x m
  · rw [show x + (k : ℝ) * (m : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      show x + (k : ℝ) * (m : ℝ) - (k : ℝ) + (j.1 : ℝ) =
        (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      auxFk_add_int_mul, auxFk_add_int_mul]

private lemma oddOddFamily_neg_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ)
    (j : Fin ((k + 1) / 2)) (x : ℝ) :
    oddOddFamily g k j (-x) = -oddOddFamily g k j x := by
  simp only [oddOddFamily_apply]; split_ifs
  · exact auxFk_neg_of_odd hodd k x
  · rw [show -x - (j.1 : ℝ) = -(x + (j.1 : ℝ)) by ring,
      show -x - (k : ℝ) + (j.1 : ℝ) = -(x + (k : ℝ) - (j.1 : ℝ)) by ring,
      auxFk_neg_of_odd hodd, auxFk_neg_of_odd hodd,
      show x + (j.1 : ℝ) = (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) by ring,
      show x + (k : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) by ring,
      auxFk_add_nat, auxFk_add_nat]; ring

private lemma memShiftInvariantInfty_oddOddFamily {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {k : ℕ} (hk : 0 < k) (j : Fin ((k + 1) / 2)) :
    Gabor.memShiftInvariantInfty g (oddOddFamily g k j) := by
  rw [oddOddFamily_def]; dsimp only; split_ifs
  · exact memShiftInvariantInfty_auxFk hk
  · have h1 : Gabor.memShiftInvariantInfty g (fun x ↦ auxFk g k (x - (j.1 : ℝ))) := by
      simpa only [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] using
        memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxFk (g := g) hk) (-(j.1 : ℤ))
    have h2 : Gabor.memShiftInvariantInfty g (fun x ↦ auxFk g k (x - (k : ℝ) + (j.1 : ℝ))) := by
      have heq : (fun x : ℝ ↦ auxFk g k (x - (k : ℝ) + (j.1 : ℝ))) =
          fun x : ℝ ↦ auxFk g k (x + ((-(k : ℤ) + (j.1 : ℤ) : ℤ) : ℝ)) :=
        funext fun x ↦ by congr 1; push_cast; ring
      rw [heq]; exact memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxFk hk) _
    exact memShiftInvariantInfty_add hg h1 h2

/-- **Theorem 3.1 `(i)`**: if `g ∈ W₀` is odd and has stable integer shifts, then for every `k > 0`
and every `x : Fin (k / 2) → ℝ`, `periodicSetLambda k x` is not a uniqueness set for `V^∞(g)`. -/
theorem thm_non_uniq_approx_lattice_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (hodd : Function.Odd g)
    (x : Fin (k / 2) → ℝ) :
    ¬ Gabor.IsUniquenessSetInfty g (periodicSetLambda k x) := by
  rw [Gabor.isUniquenessSetInfty_iff]; push Not
  rcases Nat.even_or_odd k with heven_k | hodd_k
  · let L : (Fin (k / 2 + 1) → ℂ) →ₗ[ℂ] (Fin (k / 2) → ℂ) :=
      { toFun := fun a i ↦ ∑ j : Fin (k / 2 + 1), a j * oddEvenFamily g k j (x i)
        map_add' := fun a b ↦ funext fun i ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ funext fun i ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
    obtain ⟨a, ha_ne, hLa⟩ := exists_nontrivial_ker (Nat.lt_succ_self (k / 2)) L
    let f : ℝ → ℂ := fun t ↦ ∑ j : Fin (k / 2 + 1), a j * oddEvenFamily g k j t
    have hf_mem : Gabor.memShiftInvariantInfty g f :=
      memShiftInvariantInfty_sum Finset.univ hg.memWienerShiftSpace fun j _ ↦
        memShiftInvariantInfty_const_mul
          (memShiftInvariantInfty_oddEvenFamily hg.memWienerShiftSpace hk heven_k j) (a j)
    have hf_per : ∀ t : ℝ, ∀ m : ℤ, f (t + (k : ℝ) * (m : ℝ)) = f t := fun t m ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [oddEvenFamily_add_int_mul]
    have hf_odd : ∀ t : ℝ, f (-t) = -f t := fun t ↦ by
      dsimp only [f]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [oddEvenFamily_neg_of_odd hodd, mul_neg]
    have hf_ne : f ≠ 0 := fun h0 ↦ ha_ne <| funext <|
      (Fintype.linearIndependent_iff.mp (cor_claim_linear_indep_even hg hstab hk heven_k)) a
        (funext fun t ↦ by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
            congrFun h0 t)
    have hfx : ∀ i : Fin (k / 2), f (x i) = 0 := fun i ↦ congrFun hLa i
    refine ⟨f, hf_mem, fun t ht ↦ ?_, hf_ne⟩
    obtain ⟨s, hs, m, rfl⟩ := (mem_periodicSetLambda_iff k x t).mp ht
    rw [hf_per]
    rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
    · exact hfx i
    · rw [hf_odd, hfx i, neg_zero]
    · have h0 := hf_odd 0; rw [neg_zero] at h0; linear_combination (1 / 2 : ℂ) * h0
    · have hhalf := hf_odd ((k : ℝ) / 2)
      have hper := hf_per (-(k : ℝ) / 2) 1
      rw [Int.cast_one, mul_one, show -(k : ℝ) / 2 + (k : ℝ) = (k : ℝ) / 2 by ring] at hper
      rw [show -((k : ℝ) / 2) = -(k : ℝ) / 2 by ring] at hhalf
      linear_combination (1 / 2 : ℂ) * (hhalf + hper)
  · have hlt_dim : k / 2 < (k + 1) / 2 := by obtain ⟨m, rfl⟩ := hodd_k; omega
    let L : (Fin ((k + 1) / 2) → ℂ) →ₗ[ℂ] (Fin (k / 2) → ℂ) :=
      { toFun := fun a i ↦ ∑ j : Fin ((k + 1) / 2), a j * oddOddFamily g k j (x i)
        map_add' := fun a b ↦ funext fun i ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ funext fun i ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
    obtain ⟨a, ha_ne, hLa⟩ := exists_nontrivial_ker hlt_dim L
    let f : ℝ → ℂ := fun t ↦ ∑ j : Fin ((k + 1) / 2), a j * oddOddFamily g k j t
    have hf_mem : Gabor.memShiftInvariantInfty g f :=
      memShiftInvariantInfty_sum Finset.univ hg.memWienerShiftSpace fun j _ ↦
        memShiftInvariantInfty_const_mul
          (memShiftInvariantInfty_oddOddFamily hg.memWienerShiftSpace hk j) (a j)
    have hf_per : ∀ t : ℝ, ∀ m : ℤ, f (t + (k : ℝ) * (m : ℝ)) = f t := fun t m ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [oddOddFamily_add_int_mul]
    have hf_odd : ∀ t : ℝ, f (-t) = -f t := fun t ↦ by
      dsimp only [f]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [oddOddFamily_neg_of_odd hodd, mul_neg]
    have hf_ne : f ≠ 0 := fun h0 ↦ ha_ne <| funext <|
      (Fintype.linearIndependent_iff.mp (cor_claim_linear_indep_odd hg hstab hodd_k)) a
        (funext fun t ↦ by
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
            congrFun h0 t)
    have hfx : ∀ i : Fin (k / 2), f (x i) = 0 := fun i ↦ congrFun hLa i
    refine ⟨f, hf_mem, fun t ht ↦ ?_, hf_ne⟩
    obtain ⟨s, hs, m, rfl⟩ := (mem_periodicSetLambda_iff k x t).mp ht
    rw [hf_per]
    rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
    · exact hfx i
    · rw [hf_odd, hfx i, neg_zero]
    · have h0 := hf_odd 0; rw [neg_zero] at h0; linear_combination (1 / 2 : ℂ) * h0
    · have hhalf := hf_odd ((k : ℝ) / 2)
      have hper := hf_per (-(k : ℝ) / 2) 1
      rw [Int.cast_one, mul_one, show -(k : ℝ) / 2 + (k : ℝ) = (k : ℝ) / 2 by ring] at hper
      rw [show -((k : ℝ) / 2) = -(k : ℝ) / 2 by ring] at hhalf
      linear_combination (1 / 2 : ℂ) * (hhalf + hper)

private lemma evenOddFamily_add_int_mul (g : ℝ → ℂ) (k : ℕ) (j : Fin ((k + 1) / 2)) (x : ℝ)
    (m : ℤ) :
    evenOddFamily g k j (x + (k : ℝ) * (m : ℝ)) = (-1 : ℂ) ^ m * evenOddFamily g k j x := by
  simp only [evenOddFamily_apply]; split_ifs
  · exact auxPhik_add_int_mul g k x m
  · rw [show x + (k : ℝ) * (m : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      show x + (k : ℝ) * (m : ℝ) - (k : ℝ) + (j.1 : ℝ) =
        (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) * (m : ℝ) by ring,
      auxPhik_add_int_mul, auxPhik_add_int_mul]; ring

private lemma evenOddFamily_neg_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ)
    (j : Fin ((k + 1) / 2)) (x : ℝ) :
    evenOddFamily g k j (-x) = evenOddFamily g k j x := by
  simp only [evenOddFamily_apply]; split_ifs
  · exact auxPhik_neg_of_even heven k x
  · rw [show -x - (j.1 : ℝ) = -(x + (j.1 : ℝ)) by ring,
      show -x - (k : ℝ) + (j.1 : ℝ) = -(x + (k : ℝ) - (j.1 : ℝ)) by ring,
      auxPhik_neg_of_even heven, auxPhik_neg_of_even heven,
      show x + (j.1 : ℝ) = (x - (k : ℝ) + (j.1 : ℝ)) + (k : ℝ) by ring,
      show x + (k : ℝ) - (j.1 : ℝ) = (x - (j.1 : ℝ)) + (k : ℝ) by ring,
      auxPhik_add_nat, auxPhik_add_nat]; ring

private lemma memShiftInvariantInfty_evenOddFamily {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {k : ℕ} (hk : 0 < k) (j : Fin ((k + 1) / 2)) :
    Gabor.memShiftInvariantInfty g (evenOddFamily g k j) := by
  rw [evenOddFamily_def]; dsimp only; split_ifs
  · exact memShiftInvariantInfty_auxPhik hk
  · have h1 : Gabor.memShiftInvariantInfty g (fun x ↦ auxPhik g k (x - (j.1 : ℝ))) := by
      simpa only [sub_eq_add_neg, Int.cast_neg, Int.cast_natCast] using
        memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxPhik (g := g) hk) (-(j.1 : ℤ))
    have h2 : Gabor.memShiftInvariantInfty g
        (fun x ↦ (-1 : ℂ) * auxPhik g k (x - (k : ℝ) + (j.1 : ℝ))) := by
      rw [show (fun x : ℝ ↦ (-1 : ℂ) * auxPhik g k (x - (k : ℝ) + (j.1 : ℝ))) =
          fun x : ℝ ↦ (-1 : ℂ) * auxPhik g k (x + ((-(k : ℤ) + (j.1 : ℤ) : ℤ) : ℝ)) from
        funext fun x ↦ by congr 2; push_cast; ring]
      exact memShiftInvariantInfty_const_mul
        (memShiftInvariantInfty_add_int (memShiftInvariantInfty_auxPhik hk) _) (-1)
    simpa only [neg_one_mul, sub_eq_add_neg] using memShiftInvariantInfty_add hg h1 h2

/-- **Theorem 3.1 `(ii)` (odd `k`)**: if `g ∈ W₀` is even and has stable integer shifts, then for
every odd `k` and every `x : Fin ((k - 1) / 2) → ℝ`, `periodicSetGamma k x` is not a uniqueness
set for `V^∞(g)`. -/
theorem thm_non_uniq_approx_lattice_even_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hodd_k : Odd k) (heven : Function.Even g)
    (x : Fin ((k - 1) / 2) → ℝ) :
    ¬ Gabor.IsUniquenessSetInfty g (periodicSetGamma k x) := by
  rw [Gabor.isUniquenessSetInfty_iff]; push Not
  have hlt_dim : (k - 1) / 2 < (k + 1) / 2 := by obtain ⟨m, rfl⟩ := hodd_k; omega
  let L : (Fin ((k + 1) / 2) → ℂ) →ₗ[ℂ] (Fin ((k - 1) / 2) → ℂ) :=
    { toFun := fun a i ↦ ∑ j : Fin ((k + 1) / 2), a j * evenOddFamily g k j (x i)
      map_add' := fun a b ↦ funext fun i ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨a, ha_ne, hLa⟩ := exists_nontrivial_ker hlt_dim L
  let f : ℝ → ℂ := fun t ↦ ∑ j : Fin ((k + 1) / 2), a j * evenOddFamily g k j t
  have hf_mem : Gabor.memShiftInvariantInfty g f :=
    memShiftInvariantInfty_sum Finset.univ hg.memWienerShiftSpace fun j _ ↦
      memShiftInvariantInfty_const_mul
        (memShiftInvariantInfty_evenOddFamily hg.memWienerShiftSpace hodd_k.pos j) (a j)
  have hf_per : ∀ t : ℝ, ∀ m : ℤ, f (t + (k : ℝ) * (m : ℝ)) = (-1 : ℂ) ^ m * f t := fun t m ↦ by
    dsimp only [f]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [evenOddFamily_add_int_mul]; ring
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [evenOddFamily_neg_of_even heven]
  have hf_ne : f ≠ 0 := fun h0 ↦ ha_ne <| funext <|
    (Fintype.linearIndependent_iff.mp (cor_phi_f_linear_independence_odd hg hstab hodd_k)) a
      (funext fun t ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun h0 t)
  have hfx : ∀ i : Fin ((k - 1) / 2), f (x i) = 0 := fun i ↦ congrFun hLa i
  refine ⟨f, hf_mem, fun t ht ↦ ?_, hf_ne⟩
  obtain ⟨s, hs, m, rfl⟩ := (mem_periodicSetGamma_iff k x t).mp ht
  rw [hf_per]
  suffices h0 : f s = 0 by rw [h0, mul_zero]
  rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
  · exact hfx i
  · rw [hf_even, hfx i]
  · have hev := hf_even ((k : ℝ) / 2)
    have hper := hf_per (-(k : ℝ) / 2) 1
    rw [Int.cast_one, mul_one, zpow_one, neg_one_mul,
      show -(k : ℝ) / 2 + (k : ℝ) = (k : ℝ) / 2 by ring] at hper
    rw [show -((k : ℝ) / 2) = -(k : ℝ) / 2 by ring] at hev
    linear_combination (1 / 2 : ℂ) * (hper - hev)

/-- **Theorem 3.1 `(ii)` (even `k > 0`)**: if `g ∈ W₀` is even and has stable integer shifts, then
for every even `k > 0` and every `x : Fin (k / 2) → ℝ`, `periodicSetTheta k x` is not a uniqueness
set for `V^∞(g)`. -/
theorem thm_non_uniq_approx_lattice_even_even {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (heven_k : Even k)
    (heven : Function.Even g) (x : Fin (k / 2) → ℝ) :
    ¬ Gabor.IsUniquenessSetInfty g (periodicSetTheta k x) := by
  rw [Gabor.isUniquenessSetInfty_iff]; push Not
  let L : (Fin (k / 2 + 1) → ℂ) →ₗ[ℂ] (Fin (k / 2) → ℂ) :=
    { toFun := fun a i ↦ ∑ j : Fin (k / 2 + 1), a j * oddEvenFamily g k j (x i)
      map_add' := fun a b ↦ funext fun i ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  obtain ⟨a, ha_ne, hLa⟩ := exists_nontrivial_ker (Nat.lt_succ_self (k / 2)) L
  let f : ℝ → ℂ := fun t ↦ ∑ j : Fin (k / 2 + 1), a j * oddEvenFamily g k j t
  have hf_mem : Gabor.memShiftInvariantInfty g f :=
    memShiftInvariantInfty_sum Finset.univ hg.memWienerShiftSpace fun j _ ↦
      memShiftInvariantInfty_const_mul
        (memShiftInvariantInfty_oddEvenFamily hg.memWienerShiftSpace hk heven_k j) (a j)
  have hf_per : ∀ t : ℝ, ∀ m : ℤ, f (t + (k : ℝ) * (m : ℝ)) = f t := fun t m ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [oddEvenFamily_add_int_mul]
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [oddEvenFamily_neg_of_even heven]
  have hf_ne : f ≠ 0 := fun h0 ↦ ha_ne <| funext <|
    (Fintype.linearIndependent_iff.mp (cor_phi_f_linear_independence_even hg hstab hk heven_k)) a
      (funext fun t ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun h0 t)
  have hfx : ∀ i : Fin (k / 2), f (x i) = 0 := fun i ↦ congrFun hLa i
  refine ⟨f, hf_mem, fun t ht ↦ ?_, hf_ne⟩
  obtain ⟨s, (⟨i, rfl⟩ | ⟨i, rfl⟩), m, rfl⟩ := (mem_periodicSetTheta_iff k x t).mp ht
  · rw [hf_per]; exact hfx i
  · rw [hf_per, hf_even]; exact hfx i

/-- Bundled **Theorem 3.1**: non-uniqueness sets `Λ_k`, `Γ_k`, `Θ_k` for `V^∞(g)` when `g ∈ W₀`
has stable integer shifts and is odd or even (`k > 0`). -/
theorem thm_non_uniq_approx_lattice {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) :
    (Function.Odd g → ∀ x : Fin (k / 2) → ℝ,
        ¬ Gabor.IsUniquenessSetInfty g (periodicSetLambda k x)) ∧
      (Function.Even g →
        (Odd k → ∀ x : Fin ((k - 1) / 2) → ℝ,
          ¬ Gabor.IsUniquenessSetInfty g (periodicSetGamma k x)) ∧
        (Even k → ∀ x : Fin (k / 2) → ℝ,
          ¬ Gabor.IsUniquenessSetInfty g (periodicSetTheta k x))) :=
  ⟨fun hodd x ↦ thm_non_uniq_approx_lattice_odd hg hstab hk hodd x,
    fun heven ↦ ⟨fun hodd_k x ↦ thm_non_uniq_approx_lattice_even_odd hg hstab hodd_k heven x,
      fun heven_k x ↦ thm_non_uniq_approx_lattice_even_even hg hstab hk heven_k heven x⟩⟩

/-! ### 2. Corollary 3.2 (Parity obstructions for semi-irregular Gabor frames `G(g, Λ × ℤ)`) -/

private lemma image_add_zero_eq (Λ : Set ℝ) : (fun lam : ℝ ↦ lam + 0) '' Λ = Λ := by
  ext t; simp

/-- **Corollary 3.2 `(i)`**: for odd `g ∈ W₀` with stable integer shifts and `k > 0`,
`G(g, Λ_k × ℤ)` is not a frame for `L²(ℝ)`. -/
theorem cor_gabor_even_odd_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (hodd : Function.Odd g)
    (x : Fin (k / 2) → ℝ) :
    ¬ Gabor.IsGeneralGaborFrame g (periodicSetLambda k x) (Set.range ((↑) : ℤ → ℝ)) :=
  lem_gabor_frames_uniqueness_sets_of_parity hg (.inr hodd) (x := 0) <| by
    rw [image_add_zero_eq]; exact thm_non_uniq_approx_lattice_odd hg hstab hk hodd x

/-- **Corollary 3.2 `(ii)` (odd `k`)**: for even `g ∈ W₀` with stable integer shifts and odd `k`,
`G(g, Γ_k × ℤ)` is not a frame for `L²(ℝ)`. -/
theorem cor_gabor_even_odd_even_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hodd_k : Odd k) (heven : Function.Even g)
    (x : Fin ((k - 1) / 2) → ℝ) :
    ¬ Gabor.IsGeneralGaborFrame g (periodicSetGamma k x) (Set.range ((↑) : ℤ → ℝ)) :=
  lem_gabor_frames_uniqueness_sets_of_parity hg (.inl heven) (x := 0) <| by
    rw [image_add_zero_eq]; exact thm_non_uniq_approx_lattice_even_odd hg hstab hodd_k heven x

/-- **Corollary 3.2 `(ii)` (even `k > 0`)**: for even `g ∈ W₀` with stable integer shifts and even
`k > 0`, `G(g, Θ_k × ℤ)` is not a frame for `L²(ℝ)`. -/
theorem cor_gabor_even_odd_even_even {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (heven_k : Even k)
    (heven : Function.Even g) (x : Fin (k / 2) → ℝ) :
    ¬ Gabor.IsGeneralGaborFrame g (periodicSetTheta k x) (Set.range ((↑) : ℤ → ℝ)) :=
  lem_gabor_frames_uniqueness_sets_of_parity hg (.inl heven) (x := 0) <| by
    rw [image_add_zero_eq]; exact thm_non_uniq_approx_lattice_even_even hg hstab hk heven_k heven x

/-- Bundled **Corollary 3.2**: parity obstructions to the frame property for `G(g, Λ_k × ℤ)`,
`G(g, Γ_k × ℤ)`, and `G(g, Θ_k × ℤ)`. -/
theorem cor_gabor_even_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) :
    (Function.Odd g → ∀ x : Fin (k / 2) → ℝ,
        ¬ Gabor.IsGeneralGaborFrame g (periodicSetLambda k x) (Set.range ((↑) : ℤ → ℝ))) ∧
      (Function.Even g →
        (Odd k → ∀ x : Fin ((k - 1) / 2) → ℝ,
          ¬ Gabor.IsGeneralGaborFrame g (periodicSetGamma k x) (Set.range ((↑) : ℤ → ℝ))) ∧
        (Even k → ∀ x : Fin (k / 2) → ℝ,
          ¬ Gabor.IsGeneralGaborFrame g (periodicSetTheta k x) (Set.range ((↑) : ℤ → ℝ)))) :=
  ⟨fun hodd x ↦ cor_gabor_even_odd_odd hg hstab hk hodd x,
    fun heven ↦ ⟨fun hodd_k x ↦ cor_gabor_even_odd_even_odd hg hstab hodd_k heven x,
      fun heven_k x ↦ cor_gabor_even_odd_even_even hg hstab hk heven_k heven x⟩⟩

/-! ### 3. Corollary 3.3 (Lyubarskii--Nes rational density `m / (m + 1)` obstruction) -/

/-- For an odd function `g`, the Zak transform satisfies `Zg(-t, -x) = -Zg(t, x)`. -/
theorem zakTransform_odd_neg {g : ℝ → ℂ} (hodd : Function.Odd g) (t x : ℝ) :
    Gabor.zakTransform g (-t) (-x) = -Gabor.zakTransform g t x := by
  rw [← Gabor.zakTransform_comp_neg, show (fun s : ℝ ↦ g (-s)) = fun s : ℝ ↦ (-1 : ℂ) * g s from
    funext fun s ↦ by rw [hodd s]; ring, Gabor.zakTransform_const_mul, neg_one_mul]

/-- **Corollary 3.3 (unconditional Zibulski--Zeevi parity obstruction)**: if `β > 0`, `g ∈ W₀` is
odd, `m > 0`, and `α * β = m / (m + 1)`, then `G(g, αℤ × βℤ)` is not a Gabor frame for `L²(ℝ)`. -/
theorem cor_lyub_nes {α β : ℝ} (hβ : 0 < β) {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hodd : Function.Odd g) {m : ℕ} (hm : 0 < m) (hab : α * β = (m : ℝ) / ((m : ℝ) + 1)) :
    ¬ Gabor.IsGaborFrame g α β := by
  let gβ : ℝ → ℂ := fun y ↦ g (y / β)
  have hodd_β : Function.Odd gβ := fun y ↦ by dsimp only [gβ]; rw [neg_div, hodd]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm1R : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  let M : Matrix (Fin (m + 1)) (Fin m) ℂ := Gabor.zibulskiZeeviMatrix gβ m (m + 1) 0 0
  let starCol : Fin m ≃ Fin m :=
    { toFun := fun r ↦ ⟨(m - r.1) % m, Nat.mod_lt _ hm⟩
      invFun := fun r ↦ ⟨(m - r.1) % m, Nat.mod_lt _ hm⟩
      left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp only; by_cases h0 : r = 0
        · subst h0; simp
        · rw [Nat.mod_eq_of_lt (by omega : m - r < m), show m - (m - r) = r by omega,
            Nat.mod_eq_of_lt hr])
      right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp only; by_cases h0 : r = 0
        · subst h0; simp
        · rw [Nat.mod_eq_of_lt (by omega : m - r < m), show m - (m - r) = r by omega,
            Nat.mod_eq_of_lt hr]) }
  have hZ_col : ∀ (t : ℝ) (r : Fin m),
      Gabor.zakTransform gβ t (-((r.1 : ℝ) / (m : ℝ))) =
        Gabor.zakTransform gβ t (((starCol r).1 : ℝ) / (m : ℝ)) := fun t r ↦ by
    by_cases hr0 : r.1 = 0
    · have hsc0 : (starCol r).1 = 0 := by dsimp only [starCol]; simp [hr0]
      simp [hr0, hsc0]
    · have hsc : (starCol r).1 = m - r.1 := Nat.mod_eq_of_lt (by have := r.2; omega)
      have hdiv : ((starCol r).1 : ℝ) / (m : ℝ) = -((r.1 : ℝ) / (m : ℝ)) + ((1 : ℤ) : ℝ) := by
        rw [hsc, Nat.cast_sub r.2.le]; push_cast; field_simp [hmR]; ring
      rw [hdiv, Gabor.zakTransform_add_int_right]
  have hrow0 : ∀ r : Fin m, M 0 r = -M 0 (starCol r) := fun r ↦ by
    simp only [M, Gabor.zibulskiZeeviMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
      zero_add]
    have h := zakTransform_odd_neg hodd_β 0 ((r.1 : ℝ) / (m : ℝ))
    rw [neg_zero, hZ_col] at h; linear_combination h
  have hrows : ∀ (s : Fin (m + 1)) (hs0 : 0 < s.1), ∀ r : Fin m,
      M ⟨m + 1 - s.1, by have := s.2; omega⟩ r = -M s (starCol r) := fun s _ r ↦ by
    simp only [M, Gabor.zibulskiZeeviMatrix_apply, zero_sub, zero_add]
    have ht_eq : -((m : ℝ) / ((m + 1 : ℕ) : ℝ) * ((m + 1 - s.1 : ℕ) : ℝ)) =
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (s.1 : ℝ)) + (((-(m : ℤ) : ℤ) : ℝ)) := by
      rw [Nat.cast_sub (by have := s.2; omega)]; push_cast; field_simp [hm1R]; ring
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (((-(m : ℤ) : ℤ) : ℝ) : ℂ) *
        (((r.1 : ℝ) / (m : ℝ) : ℝ) : ℂ)) = 1 := by
      have hexp_arg : 2 * (Real.pi : ℂ) * Complex.I * (((-(m : ℤ) : ℤ) : ℝ) : ℂ) *
          (((r.1 : ℝ) / (m : ℝ) : ℝ) : ℂ) =
          (((-(r.1 : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hmR]
      rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]
    rw [ht_eq, Gabor.zakTransform_add_int_left]
    simp only [Complex.ofReal_intCast] at hexp1
    rw [hexp1, one_mul]
    have h := zakTransform_odd_neg hodd_β (-((m : ℝ) / ((m + 1 : ℕ) : ℝ) * (s.1 : ℝ)))
      (-((r.1 : ℝ) / (m : ℝ)))
    rw [neg_neg, neg_neg] at h
    rw [hZ_col] at h
    exact h
  let vecOf : (Fin (m / 2 + 1) → ℂ) → (Fin m → ℂ) := fun c r ↦
    c ⟨min r.1 ((m - r.1) % m), by
      by_cases h0 : r.1 = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m)]; omega⟩
  have hvec_sym : ∀ c (r : Fin m), vecOf c (starCol r) = vecOf c r := fun c r ↦ by
    have hinv : starCol (starCol r) = r := starCol.left_inv r
    dsimp only [vecOf]
    congr 1; ext; dsimp only
    have hsc_val : ((m - (starCol r).1) % m) = r.1 := congrArg Fin.val hinv
    have hr_val : (starCol r).1 = (m - r.1) % m := rfl
    rw [hsc_val, hr_val, min_comm]
  let L : (Fin (m / 2 + 1) → ℂ) →ₗ[ℂ] (Fin (m / 2) → ℂ) :=
    { toFun := fun c j ↦ (M.mulVec (vecOf c)) ⟨j.1 + 1, by have := j.2; omega⟩
      map_add' := fun c₁ c₂ ↦ funext fun j ↦ by
        have hv : vecOf (c₁ + c₂) = vecOf c₁ + vecOf c₂ := rfl
        simp [hv, Matrix.mulVec_add]
      map_smul' := fun z c ↦ funext fun j ↦ by
        have hv : vecOf (z • c) = z • vecOf c := rfl
        simp [hv, Matrix.mulVec_smul] }
  obtain ⟨c, hc_ne, hLc⟩ := exists_nontrivial_ker (Nat.lt_succ_self (m / 2)) L
  have hv_ne : vecOf c ≠ 0 := fun hv0 ↦ hc_ne <| funext fun k ↦ by
    by_cases hk_lt : k.1 < m
    · have hk0 := congrFun hv0 ⟨k.1, hk_lt⟩
      dsimp only [vecOf, Pi.zero_apply] at hk0
      have hmin : min k.1 ((m - k.1) % m) = k.1 := by
        by_cases h0 : k.1 = 0
        · simp [h0]
        · rw [Nat.mod_eq_of_lt (by omega : m - k.1 < m)]; have := k.2; omega
      rwa [show (⟨min k.1 ((m - k.1) % m), _⟩ : Fin (m / 2 + 1)) = k from Fin.ext hmin] at hk0
    · exfalso; have := k.2; omega
  have hMv_zero : M.mulVec (vecOf c) = 0 := by
    ext s; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hs0 : s.1 = 0
    · have hs_eq : s = 0 := Fin.ext hs0
      subst hs_eq
      have hneg : ∑ r : Fin m, M 0 r * vecOf c r = -(∑ r : Fin m, M 0 r * vecOf c r) := by
        calc ∑ r : Fin m, M 0 r * vecOf c r
            = ∑ r : Fin m, (-M 0 (starCol r)) * vecOf c (starCol r) :=
              Finset.sum_congr rfl fun r _ ↦ by rw [hrow0 r, hvec_sym c r]
          _ = -(∑ r : Fin m, M 0 (starCol r) * vecOf c (starCol r)) := by
              simp [neg_mul, Finset.sum_neg_distrib]
          _ = -(∑ r : Fin m, M 0 r * vecOf c r) := by
              rw [Equiv.sum_comp starCol (fun r ↦ M 0 r * vecOf c r)]
      linear_combination (1 / 2 : ℂ) * hneg
    · have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero hs0
      have hpair : ∑ r : Fin m, M ⟨m + 1 - s.1, by have := s.2; omega⟩ r * vecOf c r =
          -(∑ r : Fin m, M s r * vecOf c r) := by
        calc ∑ r : Fin m, M ⟨m + 1 - s.1, by have := s.2; omega⟩ r * vecOf c r
            = ∑ r : Fin m, (-M s (starCol r)) * vecOf c (starCol r) :=
              Finset.sum_congr rfl fun r _ ↦ by rw [hrows s hs_pos r, hvec_sym c r]
          _ = -(∑ r : Fin m, M s (starCol r) * vecOf c (starCol r)) := by
              simp [neg_mul, Finset.sum_neg_distrib]
          _ = -(∑ r : Fin m, M s r * vecOf c r) := by
              rw [Equiv.sum_comp starCol (fun r ↦ M s r * vecOf c r)]
      by_cases hle : s.1 ≤ m / 2
      · have hj : M.mulVec (vecOf c) ⟨(s.1 - 1) + 1, by omega⟩ = 0 :=
          congrFun hLc ⟨s.1 - 1, by omega⟩
        rw [show (⟨s.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = s from Fin.ext (by dsimp; omega)] at hj
        exact hj
      · by_cases hmid : m + 1 - s.1 = s.1
        · have hself : (⟨m + 1 - s.1, by have := s.2; omega⟩ : Fin (m + 1)) = s := Fin.ext hmid
          rw [hself] at hpair; linear_combination (1 / 2 : ℂ) * hpair
        · have hs'_pos : 0 < m + 1 - s.1 := by have := s.2; omega
          have hs'_le : m + 1 - s.1 ≤ m / 2 := by have := s.2; omega
          have hj : M.mulVec (vecOf c) ⟨(m + 1 - s.1 - 1) + 1, by omega⟩ = 0 :=
            congrFun hLc ⟨m + 1 - s.1 - 1, by omega⟩
          rw [show (⟨m + 1 - s.1 - 1 + 1, by omega⟩ : Fin (m + 1)) =
            ⟨m + 1 - s.1, by have := s.2; omega⟩ from Fin.ext (by dsimp; omega)] at hj
          simp only [Matrix.mulVec, dotProduct] at hj
          rw [hj] at hpair
          linear_combination -hpair.symm
  have hrank_lt : M.rank < m := by
    change Module.finrank ℂ ↥M.mulVecLin.range < m
    have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hdim
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨vecOf c, hMv_zero⟩, fun h0 ↦ hv_ne (congrArg Subtype.val h0)⟩
    omega
  have hab' : α * β = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hab
  rw [Gabor.isGaborFrame_of_mul_eq_rat_iff_zibulskiZeeviMatrix_rank
    hg.memWienerShiftSpace hg.continuous hβ hm (Nat.succ_pos m) hab']
  intro hall
  exact hrank_lt.ne (hall 0 ⟨le_rfl, zero_lt_one⟩ 0 ⟨le_rfl, by positivity⟩)

private lemma hasStableIntegerShifts_comp_div {g : ℝ → ℂ} {β : ℝ}
    (hstab : Gabor.HasStableScaledShifts g β⁻¹) :
    Gabor.HasStableIntegerShifts (fun x ↦ g (x / β)) := by
  simpa only [div_eq_inv_mul] using Gabor.hasStableScaledShifts_iff.mp hstab

private lemma isContWiener_comp_div {g : ℝ → ℂ} (hg : Gabor.IsContWiener g) {β : ℝ}
    (hβ : 0 < β) : Gabor.IsContWiener (fun x ↦ g (x / β)) :=
  Gabor.isContWiener_iff.mpr ⟨hg.continuous.comp (continuous_id.div_const β),
    hg.memWienerShiftSpace.comp_div hβ.ne'⟩

/-- **Corollary 3.3 even-`m` footnote** (`arxiv.tex:265`): when `m > 0` is even, with nodes
`x_j = ((j + 1) * m) / (m + 1)` (`j : Fin (m / 2)`), the union `m(ℤ + 1/2) ∪ (m / (m + 1))ℤ` is
contained in `periodicSetLambda m x`, and hence is not a uniqueness set for `V^∞(x ↦ g(x / β))`
whenever `g ∈ W₀` is odd and has stable `β⁻¹`-scaled shifts. -/
theorem cor_lyub_nes_even_footnote {β : ℝ} (hβ : 0 < β) {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableScaledShifts g β⁻¹) (hodd : Function.Odd g) {m : ℕ} (hm : 0 < m)
    (heven_m : Even m) :
    let x : Fin (m / 2) → ℝ := fun j ↦ (((j.1 : ℝ) + 1) * (m : ℝ)) / ((m : ℝ) + 1)
    (Set.range (fun n : ℤ ↦ (m : ℝ) * ((n : ℝ) + 1 / 2)) ∪
        Set.range (fun n : ℤ ↦ (m : ℝ) / ((m : ℝ) + 1) * (n : ℝ))) ⊆
      periodicSetLambda m x ∧
    ¬ Gabor.IsUniquenessSetInfty (fun y ↦ g (y / β))
      (Set.range (fun n : ℤ ↦ (m : ℝ) * ((n : ℝ) + 1 / 2)) ∪
        Set.range (fun n : ℤ ↦ (m : ℝ) / ((m : ℝ) + 1) * (n : ℝ))) := by
  intro x
  have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm_div2 : 2 * (m / 2) = m := by obtain ⟨d, rfl⟩ := heven_m; omega
  have hsub : (Set.range (fun n : ℤ ↦ (m : ℝ) * ((n : ℝ) + 1 / 2)) ∪
        Set.range (fun n : ℤ ↦ (m : ℝ) / ((m : ℝ) + 1) * (n : ℝ))) ⊆ periodicSetLambda m x := by
    rintro t (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · rw [mem_periodicSetLambda_iff]
      exact ⟨(m : ℝ) / 2, .inr (.inr rfl), n, by ring⟩
    · rw [mem_periodicSetLambda_iff]; dsimp only
      let q : ℤ := n / ((m : ℤ) + 1)
      let r : ℤ := n % ((m : ℤ) + 1)
      have hr_nn : 0 ≤ r := Int.emod_nonneg n (by positivity)
      have hr_lt : r < (m : ℤ) + 1 := Int.emod_lt_of_pos n (by positivity)
      have hn_eq : (n : ℝ) = ((m : ℝ) + 1) * (q : ℝ) + (r : ℝ) := by
        have h := Int.emod_add_mul_ediv n ((m : ℤ) + 1)
        have h' : n = ((m : ℤ) + 1) * q + r := by dsimp only [q, r]; omega
        exact_mod_cast h'
      by_cases hr0 : r = 0
      · refine ⟨0, .inr (.inl rfl), q, ?_⟩
        rw [hn_eq, hr0]; push_cast; field_simp [hm1R]; ring
      · by_cases hr_le : r ≤ (m / 2 : ℕ)
        · let idx : Fin (m / 2) := ⟨(r - 1).toNat, by omega⟩
          have hidx : (idx.1 : ℝ) + 1 = (r : ℝ) := by
            have : idx.1 + 1 = r.toNat := by dsimp only [idx]; omega
            have h1 : ((idx.1 + 1 : ℕ) : ℝ) = ((r.toNat : ℕ) : ℝ) := by exact_mod_cast this
            have h2 : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_nn
            linarith [show ((idx.1 + 1 : ℕ) : ℝ) = (idx.1 : ℝ) + 1 by push_cast; ring]
          refine ⟨x idx, .inl (.inl ⟨idx, rfl⟩), q, ?_⟩
          dsimp only [x]; rw [hidx, hn_eq]; field_simp [hm1R]; ring
        · let r' : ℕ := ((m : ℤ) + 1 - r).toNat
          let idx : Fin (m / 2) := ⟨r' - 1, by dsimp only [r']; omega⟩
          have hidx : (idx.1 : ℝ) + 1 = (m : ℝ) + 1 - (r : ℝ) := by
            have h1 : idx.1 + 1 = r' := by dsimp only [idx, r']; omega
            have h2 : (r' : ℤ) = (m : ℤ) + 1 - r := Int.toNat_of_nonneg (by omega)
            have h3 : ((idx.1 + 1 : ℕ) : ℤ) = (m : ℤ) + 1 - r := by omega
            have h4 : (((idx.1 + 1 : ℕ) : ℤ) : ℝ) = (((m : ℤ) + 1 - r : ℤ) : ℝ) :=
              congrArg Int.cast h3
            push_cast at h4; exact h4
          refine ⟨-x idx, .inl (.inr ⟨idx, rfl⟩), q + 1, ?_⟩
          dsimp only [x]; rw [hidx, hn_eq]; push_cast; field_simp [hm1R]; ring
  refine ⟨hsub, not_isUniquenessSetInfty_of_subset hsub ?_⟩
  exact thm_non_uniq_approx_lattice_odd (isContWiener_comp_div hg hβ)
    (hasStableIntegerShifts_comp_div hstab) hm (fun y ↦ by dsimp only; rw [neg_div, hodd]) x

/-- Odd-`m` lattice identity (`arxiv.tex:267`): when `m` is odd and
`x_j = ((j + 1) * m) / (m + 1)` (`j : Fin m`), `periodicSetLambda (2 * m) x` equals
`(m / (m + 1))ℤ`. -/
theorem periodicSetLambda_two_mul_odd_eq_rat_lattice {m : ℕ} (hodd_m : Odd m) :
    let x : Fin ((2 * m) / 2) → ℝ := fun j ↦ (((j.1 : ℝ) + 1) * (m : ℝ)) / ((m : ℝ) + 1)
    periodicSetLambda (2 * m) x = Set.range (fun n : ℤ ↦ (m : ℝ) / ((m : ℝ) + 1) * (n : ℝ)) := by
  intro x
  have hm : 0 < m := hodd_m.pos
  have hm1R : (m : ℝ) + 1 ≠ 0 := by positivity
  ext t; simp only [mem_periodicSetLambda_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)), q, rfl⟩
    · refine ⟨(i.1 : ℤ) + 1 + 2 * ((m : ℤ) + 1) * q, ?_⟩
      dsimp only [x]; push_cast; field_simp [hm1R]
    · refine ⟨-((i.1 : ℤ) + 1) + 2 * ((m : ℤ) + 1) * q, ?_⟩
      dsimp only [x]; push_cast; field_simp [hm1R]
    · refine ⟨2 * ((m : ℤ) + 1) * q, ?_⟩; push_cast; field_simp [hm1R]; ring
    · refine ⟨((m : ℤ) + 1) * (2 * q + 1), ?_⟩; push_cast; field_simp [hm1R]; ring
  · rintro ⟨n, rfl⟩
    let M : ℤ := 2 * ((m : ℤ) + 1)
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    let q : ℤ := n / M
    let r : ℤ := n % M
    have hr_nn : 0 ≤ r := Int.emod_nonneg n hM_pos.ne'
    have hr_lt : r < M := Int.emod_lt_of_pos n hM_pos
    have hn_eq : (n : ℝ) = (2 * ((m : ℝ) + 1)) * (q : ℝ) + (r : ℝ) := by
      have h := Int.emod_add_mul_ediv n M
      have h' : n = M * q + r := by dsimp only [q, r]; omega
      have h'' : (n : ℝ) = (M : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast h'
      simpa only [M, Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_natCast,
        Int.cast_one] using h''
    by_cases hr0 : r = 0
    · refine ⟨0, .inr (.inl rfl), q, ?_⟩
      rw [hn_eq, hr0]; push_cast; field_simp [hm1R]; ring
    · by_cases hrm1 : r = (m : ℤ) + 1
      · refine ⟨((2 * m : ℕ) : ℝ) / 2, .inr (.inr rfl), q, ?_⟩
        rw [hn_eq, hrm1]; push_cast; field_simp [hm1R]; ring
      · by_cases hr_le : r ≤ (m : ℤ)
        · let idx : Fin ((2 * m) / 2) := ⟨(r - 1).toNat, by omega⟩
          have hidx : (idx.1 : ℝ) + 1 = (r : ℝ) := by
            have h1 : ((idx.1 + 1 : ℕ) : ℤ) = r := by dsimp only [idx]; omega
            have h2 := congrArg (Int.cast (R := ℝ)) h1; push_cast at h2; exact h2
          refine ⟨x idx, .inl (.inl ⟨idx, rfl⟩), q, ?_⟩
          dsimp only [x]; rw [hidx, hn_eq]; push_cast; field_simp [hm1R]; ring
        · let idx : Fin ((2 * m) / 2) := ⟨(M - r - 1).toNat, by dsimp only [M] at hr_lt ⊢; omega⟩
          have hidx : (idx.1 : ℝ) + 1 = 2 * ((m : ℝ) + 1) - (r : ℝ) := by
            have h1 : ((idx.1 + 1 : ℕ) : ℤ) = M - r := by
              dsimp only [idx, M] at hr_lt ⊢; omega
            have h2 := congrArg (Int.cast (R := ℝ)) h1
            dsimp only [M] at h2; push_cast at h2; exact h2
          refine ⟨-x idx, .inl (.inr ⟨idx, rfl⟩), q + 1, ?_⟩
          dsimp only [x]; rw [hidx, hn_eq]; push_cast; field_simp [hm1R]; ring

/-- **Corollary 3.3 (Section 3.1 shift-invariant proof)**: under `HasStableScaledShifts g β⁻¹`,
Theorem 3.1 `(i)` and Lemma 2.1 directly yield `¬ IsGaborFrame g α β` at `α * β = m / (m + 1)`. -/
theorem cor_lyub_nes_via_shiftInvariant {α β : ℝ} (hβ : 0 < β) {g : ℝ → ℂ}
    (hg : Gabor.IsContWiener g) (hstab : Gabor.HasStableScaledShifts g β⁻¹) (hodd : Function.Odd g)
    {m : ℕ} (hm : 0 < m) (hab : α * β = (m : ℝ) / ((m : ℝ) + 1)) :
    ¬ Gabor.IsGaborFrame g α β := by
  rw [Gabor.isGaborFrame_comp_div_iff hβ, hab]
  have hrat_ne : (m : ℝ) / ((m : ℝ) + 1) ≠ 0 := div_ne_zero (by positivity) (by positivity)
  rw [← Gabor.isGeneralGaborFrame_range_int_iff hrat_ne]
  refine lem_gabor_frames_uniqueness_sets_of_parity (isContWiener_comp_div hg hβ)
    (.inr fun y ↦ by dsimp only; rw [neg_div, hodd]) (x := 0) ?_
  rw [image_add_zero_eq]
  rcases Nat.even_or_odd m with heven_m | hodd_m
  · exact not_isUniquenessSetInfty_of_subset Set.subset_union_right
      (cor_lyub_nes_even_footnote hβ hg hstab hodd hm heven_m).2
  · rw [← periodicSetLambda_two_mul_odd_eq_rat_lattice hodd_m]
    exact thm_non_uniq_approx_lattice_odd (isContWiener_comp_div hg hβ)
      (hasStableIntegerShifts_comp_div hstab) (by omega)
      (fun y ↦ by dsimp only; rw [neg_div, hodd]) _

/-! ### 4. Concrete Gaussian and Hermite-Gaussian non-vacuity witnesses -/

/-- The Gaussian window `x ↦ 2^{1/4} e^{-π x²}` is even. -/
theorem even_gaussianWindow : Function.Even Gabor.gaussianWindow :=
  Gabor.gaussianWindow_neg

/-- The first Hermite-Gaussian window `x ↦ x * gaussianWindow x`. -/
def oddGaussianWindow (x : ℝ) : ℂ := (x : ℂ) * Gabor.gaussianWindow x

/-- Definitional equation for `oddGaussianWindow`. -/
theorem oddGaussianWindow_def :
    oddGaussianWindow = fun x : ℝ ↦ (x : ℂ) * Gabor.gaussianWindow x := by rfl

/-- Evaluation formula for `oddGaussianWindow`. -/
@[simp, grind =] theorem oddGaussianWindow_apply (x : ℝ) :
    oddGaussianWindow x = (x : ℂ) * Gabor.gaussianWindow x := by rfl

/-- `oddGaussianWindow` is an odd function. -/
theorem odd_oddGaussianWindow : Function.Odd oddGaussianWindow := fun x ↦ by
  simp only [oddGaussianWindow_apply, Complex.ofReal_neg, Gabor.gaussianWindow_neg, neg_mul]

/-- `oddGaussianWindow` belongs to the continuous Wiener space `W₀`. -/
theorem isContWiener_oddGaussianWindow : Gabor.IsContWiener oddGaussianWindow := by
  have hcont : Continuous oddGaussianWindow := by
    rw [oddGaussianWindow_def]; exact Complex.continuous_ofReal.mul Gabor.continuous_gaussianWindow
  refine Gabor.isContWiener_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_of_exp_decay
    hcont.aestronglyMeasurable one_pos (C := (2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity) fun x ↦ ?_⟩
  rw [oddGaussianWindow_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Gabor.gaussianWindow_apply, norm_mul, Complex.norm_real, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  have hle1 : |x| ≤ Real.exp (Real.pi * x ^ 2 - |x|) := by
    have htri : |x| - 1 ≤ Real.pi * x ^ 2 - |x| := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, Real.two_le_pi]
    exact (Real.add_one_le_exp (|x| - 1)).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr htri)
  calc |x| * Real.exp (-(Real.pi * x ^ 2))
      ≤ Real.exp (Real.pi * x ^ 2 - |x|) * Real.exp (-(Real.pi * x ^ 2)) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)
    _ = Real.exp (-1 * |x|) := by rw [← Real.exp_add]; congr 1; ring

/-- `oddGaussianWindow` has stable integer shifts. -/
theorem hasStableIntegerShifts_oddGaussianWindow :
    Gabor.HasStableIntegerShifts oddGaussianWindow := by
  have h := (Gabor.areMutuallyIndependent_iff.mp
    Gabor.areMutuallyIndependent_finTwo_gaussianWindow).1 1
  simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, oddGaussianWindow_def] using h

/-- Joint non-vacuity witness for the even-generator branch of Theorem 3.1 and Corollary 3.2
(at both odd `k = 1` and even `k = 2`) using `Gabor.gaussianWindow`. -/
theorem witness_single_generator_even :
    Gabor.IsContWiener Gabor.gaussianWindow ∧
      Gabor.HasStableIntegerShifts Gabor.gaussianWindow ∧
      Function.Even Gabor.gaussianWindow ∧
      ¬ Gabor.IsUniquenessSetInfty Gabor.gaussianWindow (periodicSetGamma 1 Fin.elim0) ∧
      ¬ Gabor.IsGeneralGaborFrame Gabor.gaussianWindow (periodicSetGamma 1 Fin.elim0)
          (Set.range ((↑) : ℤ → ℝ)) ∧
      ¬ Gabor.IsUniquenessSetInfty Gabor.gaussianWindow (periodicSetTheta 2 (fun _ ↦ (1 / 2 : ℝ))) ∧
      ¬ Gabor.IsGeneralGaborFrame Gabor.gaussianWindow (periodicSetTheta 2 (fun _ ↦ (1 / 2 : ℝ)))
          (Set.range ((↑) : ℤ → ℝ)) :=
  ⟨Gabor.isContWiener_gaussianWindow, Gabor.hasStableIntegerShifts_gaussianWindow,
    even_gaussianWindow,
    thm_non_uniq_approx_lattice_even_odd Gabor.isContWiener_gaussianWindow
      Gabor.hasStableIntegerShifts_gaussianWindow odd_one even_gaussianWindow Fin.elim0,
    cor_gabor_even_odd_even_odd Gabor.isContWiener_gaussianWindow
      Gabor.hasStableIntegerShifts_gaussianWindow odd_one even_gaussianWindow Fin.elim0,
    thm_non_uniq_approx_lattice_even_even Gabor.isContWiener_gaussianWindow
      Gabor.hasStableIntegerShifts_gaussianWindow two_pos even_two even_gaussianWindow _,
    cor_gabor_even_odd_even_even Gabor.isContWiener_gaussianWindow
      Gabor.hasStableIntegerShifts_gaussianWindow two_pos even_two even_gaussianWindow _⟩

/-- Joint non-vacuity witness for the odd-generator branch of Theorem 3.1, Corollary 3.2, and
Corollary 3.3 (`α = 1 / 2`, `β = 1`, `m = 1`) using `oddGaussianWindow`. -/
theorem witness_single_generator_odd :
    Gabor.IsContWiener oddGaussianWindow ∧
      Gabor.HasStableIntegerShifts oddGaussianWindow ∧
      Function.Odd oddGaussianWindow ∧
      ¬ Gabor.IsUniquenessSetInfty oddGaussianWindow (periodicSetLambda 2 (fun _ ↦ (1 / 2 : ℝ))) ∧
      ¬ Gabor.IsGeneralGaborFrame oddGaussianWindow (periodicSetLambda 2 (fun _ ↦ (1 / 2 : ℝ)))
          (Set.range ((↑) : ℤ → ℝ)) ∧
      ¬ Gabor.IsGaborFrame oddGaussianWindow (1 / 2) 1 :=
  ⟨isContWiener_oddGaussianWindow, hasStableIntegerShifts_oddGaussianWindow, odd_oddGaussianWindow,
    thm_non_uniq_approx_lattice_odd isContWiener_oddGaussianWindow
      hasStableIntegerShifts_oddGaussianWindow two_pos odd_oddGaussianWindow _,
    cor_gabor_even_odd_odd isContWiener_oddGaussianWindow
      hasStableIntegerShifts_oddGaussianWindow two_pos odd_oddGaussianWindow _,
    cor_lyub_nes one_pos isContWiener_oddGaussianWindow odd_oddGaussianWindow one_pos
      (by norm_num)⟩

end Papers.arxiv_2606_31450
