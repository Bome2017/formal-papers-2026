module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Papers.arxiv_2609_38865.BlockParameters
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.IntervalPlacement
import Papers.arxiv_2609_38865.ModularSumsets
import Papers.arxiv_2609_38865.ResidueAvoidance

/-!
# Target-Window Block Decomposition and Isolated Subinterval Construction

This module formalizes the target-window covering and subinterval isolation construction from
Section 3 of Shi-Qiang Chen's preprint `arXiv:2609.38865` under standard Lean axioms:

* **Modular target congruence and base digit coverings**: constructs the shifted residue
  representative `f = e_j + (h - 1) B_0` avoiding `e_j (mod q_j)` with `h f ≡ t (mod q_j)`,
  together with Chinese remainder lifts and base-`M` digit block coverings at scale `Q M^{h - 1}`
  for `h ≥ 3` and asymmetric binary coverings at scale `Q M` for `h = 2`.
* **Block-interval placement and subinterval isolation**: shifts the base digit blocks by
  `Q`-multiples `H_i` near `α O_i L` and compensating translates `c_m = c_* + m G` near `α C L`,
  applies overlapping-block isolation inside `windowK ρ L ⊆ windowJ ρ L`, and perturbs `(Ṽ, Ũ)`
  via bounded zero-sum `Q`-shifts to achieve full prefix-residue avoidance while isolating an
  inner closed integer interval `J₁ ⊆ J₀` of length `Θ(T)` disjoint from `V + ∑ i, U_i`.

## Main declarations

* `Papers.arxiv_2609_38865.lem35`: uniform window decomposition producing nested closed integer
  intervals `J₁ = [uJ₁, vJ₁] ⊆ J₀ = [uJ₀, vJ₀] ⊆ windowK ρ L` and residue-avoiding summands
  `V ⊆ B_C(L)` and `U_i ⊆ B_{O_i}(L)` covering `(windowJ ρ L \ J₀) ∩ (t + q_j ℤ)` while keeping
  `J₁` disjoint from `V + ∑ i, U_i`.

## Source correspondence

Corresponds to `Chen20260930.tex`, lines 2350–2845:

*  (–): `lem35`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Finset Pointwise

/-! ### 1. Finset Sum Packing, Modular Target Residue, and Scale Helpers -/

private lemma sum_fin_split_head {M : Type*} [AddCommMonoid M] {h : ℕ} (hh : 2 ≤ h)
    (f : Fin h → M) :
    ∑ ν : Fin h, f ν = f ⟨0, by omega⟩ + ∑ i : Fin (h - 1), f ⟨i.val + 1, by omega⟩ := by
  let νC : Fin h := ⟨0, by omega⟩
  let νO : Fin (h - 1) → Fin h := fun i ↦ ⟨i.val + 1, by omega⟩
  have hnotMem : νC ∉ Set.range νO := fun ⟨_, hi⟩ ↦ by
    have hval := congrArg Fin.val hi; dsimp only [νC, νO] at hval; omega
  have hinj : Function.Injective νO := fun _ _ hij ↦
    Fin.ext (by have := congrArg Fin.val hij; dsimp only [νO] at this; omega)
  have hcov : ∀ ν : Fin h, ν = νC ∨ ν ∈ Set.range νO := fun ν ↦ by
    rcases Nat.eq_zero_or_pos ν.val with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr ⟨⟨ν.val - 1, by omega⟩, Fin.ext (by dsimp only [νO]; omega)⟩
  exact sum_fin_eq_add_sum_of_compl_singleton hnotMem hinj hcov f

private lemma biUnion_add_distrib {α : Type*} (s : Finset α)
    (f : α → Finset ℤ) (B : Finset ℤ) :
    s.biUnion f + B = s.biUnion (fun m ↦ f m + B) := by
  ext z; simp only [Finset.mem_add, Finset.mem_biUnion]
  exact ⟨fun ⟨x, ⟨m, hm, hx⟩, y, hy, h⟩ ↦ ⟨m, hm, x, hx, y, hy, h⟩,
    fun ⟨m, hm, x, hx, y, hy, h⟩ ↦ ⟨x, ⟨m, hm, hx⟩, y, hy, h⟩⟩

private lemma singleton_translate_card (c : ℤ) (R : Finset ℤ) :
    #(({c} : Finset ℤ) + R) = #R := by
  have heq : ({c} : Finset ℤ) + R = R.image (fun r ↦ c + r) := by
    ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image, exists_eq_left]
  rw [heq]; exact Finset.card_image_of_injective R fun _ _ hxy ↦ by linarith

private lemma lem35_f_cong_props {h a q : ℕ} {q₀ : ℝ} {r t : ℤ} (hh : 2 ≤ h)
    (hq0 : 10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) < q₀) (hq : q₀ < (q : ℝ))
    (hr : r ≡ (a : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q : ℤ)])
    (ht : t ≡ (a : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q : ℤ)]) :
    let f : ℤ := (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ)
    (h : ℤ) * f ≡ t [ZMOD (q : ℤ)] ∧
      ((f : ZMod q) ≠ ((a : ℤ) : ZMod q)) ∧ ¬ (f ≡ (a : ℤ) [ZMOD (q : ℤ)]) := by
  intro f
  have ht_mod := lem33_target_modEq (by omega : 1 ≤ h) hr ht
  have hhf_eq : (h : ℤ) * f =
      (h : ℤ) * (a : ℤ) + ((h - 1 : ℕ) : ℤ) * (h : ℤ) * (shiftBase h : ℤ) := by dsimp [f]; ring
  have hhf_mod : (h : ℤ) * f ≡ t [ZMOD (q : ℤ)] := hhf_eq ▸ ht_mod.symm
  have hlt_real : (((h - 1) * shiftBase h : ℕ) : ℝ) < (q : ℝ) := by
    have hp_le : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    have hmul1 : ((h - 1 : ℕ) : ℝ) * (shiftBase h : ℝ) ≤ 10 * (h : ℝ) ^ 2 * (shiftBase h : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    push_cast; exact (hmul1.trans_lt hq0).trans hq
  have hpB_lt : (h - 1) * shiftBase h < q := Nat.cast_lt.mp hlt_real
  have hpB_pos : 0 < (h - 1) * shiftBase h := by
    rw [shiftBase_def]; exact Nat.mul_pos (by omega) (by omega)
  have hnot_mod : ¬ (f ≡ (a : ℤ) [ZMOD (q : ℤ)]) := fun hmod ↦ by
    have hdvd : (q : ℤ) ∣ f - (a : ℤ) := hmod.symm.dvd
    have hdiff : f - (a : ℤ) = (((h - 1) * shiftBase h : ℕ) : ℤ) := by
      dsimp only [f]; push_cast; ring
    rw [hdiff] at hdvd; exact Nat.not_dvd_of_pos_of_lt hpB_pos hpB_lt (Int.ofNat_dvd.mp hdvd)
  exact ⟨hhf_mod, fun heq ↦ hnot_mod ((ZMod.intCast_eq_intCast_iff f (a : ℤ) q).mp heq), hnot_mod⟩

private lemma exists_crt_single_witness {h N k j : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {q₀ Cstar : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    {f : ℤ} (hf_ne : (f : ZMod (q j)) ≠ ((e j : ℤ) : ZMod (q j))) :
    let Q := primeProd q k
    ∃ z₀ : ℤ, 0 ≤ z₀ ∧ z₀ < (Q : ℤ) ∧
      z₀ ≡ f [ZMOD (q j : ℤ)] ∧ ∀ ν ∈ Finset.Icc 1 k, ¬ (z₀ ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) := by
  classical
  intro Q
  have hq_iff := primeGrowthSeq_iff.mp hq
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hprime : ∀ ν ∈ Finset.Icc 1 k, Nat.Prime (q ν) := fun ν hν ↦ hq_iff.1 ν (hsub hν)
  have hq5 : ∀ ν ∈ Finset.Icc 1 k, 5 ≤ q ν := fun ν hν ↦
    hq.five_le hh (Finset.mem_Icc.mp hν).1 ((Finset.mem_Icc.mp hν).2.trans hkN)
  have hq2 : ∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν := fun ν hν ↦ le_trans (by decide : 2 ≤ 5) (hq5 ν hν)
  have hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν) :=
    fun μ hμ ν hν hμν ↦ (Nat.coprime_primes (hprime μ hμ) (hprime ν hν)).mpr
      (hq_iff.2.1 μ (hsub hμ) ν (hsub hν) hμν)
  let Zfam : (ν : ℕ) → Fin 1 → Finset (ZMod (q ν)) := fun ν _ ↦
    if hνj : ν = j then {hνj ▸ (f : ZMod (q j))}
    else if ν ∈ Finset.Icc 1 k then {((e ν : ℤ) : ZMod (q ν)) + 1} else ∅
  have hcard : #(crtLiftSet k q (fun ν ↦ Zfam ν 0)) = 1 := by
    rw [lem23_card hk1 (le_refl 1) hq2 hcop Zfam 0]
    refine Finset.prod_eq_one fun ν _ ↦ ?_; dsimp only [Zfam]; split_ifs <;> simp
  obtain ⟨z₀, hz₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < #(crtLiftSet k q (fun ν ↦ Zfam ν 0)))
  obtain ⟨hz₀_nn, hz₀_lt, hz₀_coord⟩ := mem_crtLiftSet.mp hz₀_mem
  rw [← primeProd_def q k] at hz₀_lt
  refine ⟨z₀, hz₀_nn, hz₀_lt, ?_,
    fun ν hν ↦ lem23_disjoint_coset Zfam 0 ν hν (e ν : ℤ) ?_ z₀ hz₀_mem⟩
  · have hj_mem := hz₀_coord j hj
    simp only [Zfam, ↓reduceDIte, Finset.mem_singleton] at hj_mem
    exact (ZMod.intCast_eq_intCast_iff z₀ f (q j)).mp hj_mem
  · by_cases hνj : ν = j
    · subst hνj; simp only [Zfam, ↓reduceDIte, Finset.mem_singleton]; exact hf_ne.symm
    · simp only [Zfam, hνj, ↓reduceDIte, hν, ↓reduceIte, Finset.mem_singleton]
      have : Fact (Nat.Prime (q ν)) := ⟨hprime ν hν⟩
      exact fun heq ↦ one_ne_zero (add_left_cancel (heq.symm.trans (add_zero _).symm))

private lemma mod_primeProd_transfer {k j : ℕ} (hj : j ∈ Finset.Icc 1 k) {e q : ℕ → ℕ}
    {x z f : ℤ} (hxz : x ≡ z [ZMOD (primeProd q k : ℤ)]) (hzf : z ≡ f [ZMOD (q j : ℤ)])
    (hz_av : ∀ ν ∈ Finset.Icc 1 k, ¬ (z ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) :
    x ≡ f [ZMOD (q j : ℤ)] ∧ ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) := by
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  have hdvd_j : (q j : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hj1 hjk)
  refine ⟨(hxz.of_dvd hdvd_j).trans hzf, fun ν hν hx_mod ↦ ?_⟩
  obtain ⟨hν1, hνk⟩ := Finset.mem_Icc.mp hν
  have hdvd_ν : (q ν : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hν1 hνk)
  exact hz_av ν hν ((hxz.of_dvd hdvd_ν).symm.trans hx_mod)

private lemma five_le_primeProd_of_growth {h N k : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {q₀ Cstar : ℝ} {q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q) :
    5 ≤ primeProd q k :=
  le_trans (hq.five_le hh le_rfl (hk1.trans hkN))
    (Nat.le_of_dvd (primeProd_pos fun ν hν ↦
      ((primeGrowthSeq_iff.mp hq).1 ν (Finset.Icc_subset_Icc_right hkN hν)).pos)
      (dvd_primeProd q le_rfl hk1))

/-! ### 2. Base Digit-Block Constructions for `h ≥ 3` and `h = 2` -/

private lemma sum_const_singleton_zmod {q : ℕ} (p : ℕ) (x : ZMod q) :
    (∑ _i : Fin p, ({x} : Finset (ZMod q))) = {(p : ZMod q) * x} := by
  induction p with
  | zero => ext y; simp [Finset.mem_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ih, Finset.singleton_add_singleton]; congr 1; push_cast; ring

private lemma lem35_base_ge_three {h b N k j T : ℕ} (hh3 : 3 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {ρ R σ ζ η q₀ Cstar : ℝ}
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (hT_large : 1 ≤ (ζ / (2 : ℝ) ^ h) * (T : ℝ))
    {f t : ℤ} (hhf : (h : ℤ) * f ≡ t [ZMOD (q j : ℤ)])
    (hf_ne : (f : ZMod (q j)) ≠ ((e j : ℤ) : ZMod (q j))) :
    let Q := primeProd q k
    let d := h - 1
    let D_h := 3 * (d + 1) + 2 * h * (h + 1)
    ∃ (S G : ℕ) (cstar : ℤ) (R_V : Finset ℤ) (E : Fin (h - 1) → Finset ℤ),
      D_h * Q < S ∧ G = S - (d + 1) * Q ∧ (Q : ℤ) ∣ (G : ℤ) ∧
      (S : ℝ) ≤ ζ * (T : ℝ) ∧
      (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) ∧
      R_V.Nonempty ∧ R_V ⊆ Finset.Ico 0 (Q : ℤ) ∧
      (∀ i : Fin (h - 1), E i ⊆ Finset.Ico 0 (S : ℤ)) ∧
      (∀ u ∈ Finset.Icc ((d : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)),
        u ≡ t - cstar [ZMOD (q j : ℤ)] → u ∈ R_V + ∑ i : Fin (h - 1), E i) ∧
      (R_V + ∑ i : Fin (h - 1), E i ⊆
        Finset.Icc 0 ((S : ℤ) + ((d : ℤ) - 1) * (Q : ℤ))) ∧
      (∀ r_v ∈ R_V, cstar + r_v ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (cstar + r_v ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      (∀ i : Fin (h - 1), ∀ x ∈ E i, x ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      #R_V = 1 ∧
      (∀ i : Fin (h - 1), (#(E i) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ))) := by
  intro Q d D_h
  have hh2 : 2 ≤ h := by omega
  have hd2 : 2 ≤ d := by omega
  have hdh : d ≤ h := Nat.sub_le h 1
  have hQ5 : 5 ≤ Q := five_le_primeProd_of_growth hh2 hk1 hkN hq
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hfp := fixedParamBounds_iff.mp hbounds
  have hζ_pos : 0 < ζ := hfp.2.2.2.2.2.2.1
  have hζ_le_half : ζ ≤ 1 / 2 := (le_min_iff.mp hfp.2.2.2.2.2.2.2.1).1
  have hη_pos : 0 < η := hfp.2.2.2.2.2.2.2.2.1
  have hη_pow : η ≤ ζ / (2 : ℝ) ^ (h - 1) :=
    (le_min_iff.mp (le_min_iff.mp hfp.2.2.2.2.2.2.2.2.2.1).1).2
  have hη_Dh : η ≤ ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1)) :=
    (le_min_iff.mp hfp.2.2.2.2.2.2.2.2.2.2.1).1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < (ζ / (2 : ℝ) ^ h) * (T : ℝ) := lt_of_lt_of_le zero_lt_one hT_large
    exact pos_of_mul_pos_right this (by positivity)
  let Sfam : Fin d → Finset (ZMod (q j)) := fun _ ↦ {(f : ZMod (q j))}
  obtain ⟨R_set, hR_ne_sub, hR_mod_j, hR_av, hR_sum, hR_card⟩ :=
    lem27 hd2 hdh hk1 hkN hj hq Sfam (fun _ ↦ Finset.singleton_nonempty _)
      (fun _ hmem ↦ hf_ne (Finset.mem_singleton.mp hmem).symm)
  obtain ⟨z₀, _, _, hz₀_mod, hz₀_av⟩ :=
    exists_crt_single_witness hh2 hk1 hkN hj hq hf_ne
  let α : ℝ := (ζ * (T : ℝ) / (Q : ℝ)) ^ (1 / (d : ℝ))
  let M : ℕ := ⌊α⌋₊
  let S : ℕ := Q * M ^ d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_nn : 0 ≤ α := Real.rpow_nonneg (by positivity) _
  have h2_le_α : (2 : ℝ) ≤ α := by
    have h1 : (2 : ℝ) ^ d ≤ ζ * (T : ℝ) / (Q : ℝ) := by
      have hmul : (Q : ℝ) * (2 : ℝ) ^ d ≤ ζ * (T : ℝ) := by
        have h2 : η * (2 : ℝ) ^ d ≤ ζ := (le_div_iff₀ (by positivity)).mp hη_pow
        calc
          (Q : ℝ) * (2 : ℝ) ^ d ≤ (η * (T : ℝ)) * (2 : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hQT (by positivity)
          _ = (η * (2 : ℝ) ^ d) * (T : ℝ) := by ring
          _ ≤ ζ * (T : ℝ) := mul_le_mul_of_nonneg_right h2 hT_pos.le
      exact (le_div_iff₀' hQ_pos).mpr hmul
    have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have hl : ((2 : ℝ) ^ d) ^ (1 / (d : ℝ)) = 2 := by
      rw [← Real.rpow_natCast 2 d, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rwa [hl] at hr
  have hM2 : 2 ≤ M := (Nat.le_floor_iff hα_nn).mpr (by exact_mod_cast h2_le_α)
  have hM_le : (M : ℝ) ≤ α := Nat.floor_le hα_nn
  have hhalf_M : (1 / 2 : ℝ) * α ≤ (M : ℝ) := by
    have hM2_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith [Nat.lt_floor_add_one α]
  have hα_pow : α ^ d = ζ * (T : ℝ) / (Q : ℝ) := by
    rw [← Real.rpow_natCast α d, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hS_cast : (S : ℝ) = (Q : ℝ) * (M : ℝ) ^ d := by simp [S]
  have hS_ub : (S : ℝ) ≤ ζ * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (hα_pow ▸ pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le d) hQ_pos.le
    rwa [← hS_cast, mul_div_cancel₀ _ hQ_pos.ne'] at hmul
  have hS_lb : (ζ / (2 : ℝ) ^ d) * (T : ℝ) ≤ (S : ℝ) := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (by norm_num) hα_nn) hhalf_M d
    rw [mul_pow, one_div_pow, hα_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hQ_pos.le
    rw [← hS_cast] at hmul
    exact (by field_simp : (ζ / (2 : ℝ) ^ d) * (T : ℝ) =
      (Q : ℝ) * (1 / (2 : ℝ) ^ d * (ζ * (T : ℝ) / (Q : ℝ)))).trans_le hmul
  have hDh_lt : (D_h : ℝ) < (2 * (h : ℝ) + 3) * ((h : ℝ) + 1) := by
    have hd_add : d + 1 = h := Nat.sub_add_cancel (by omega)
    have hDh_eq : D_h = 3 * h + 2 * h * (h + 1) := by dsimp only [D_h]; rw [hd_add]
    rw [hDh_eq]
    push_cast
    linarith
  have hDhQ_lt : ((D_h * Q : ℕ) : ℝ) < (ζ / (2 : ℝ) ^ h) * (T : ℝ) := by
    have h1 : (D_h : ℝ) * η < ζ / (2 : ℝ) ^ h := by
      have hden_pos : (0 : ℝ) < (2 * (h : ℝ) + 3) * ((h : ℝ) + 1) := by positivity
      have h2 : ((2 * (h : ℝ) + 3) * ((h : ℝ) + 1)) * η ≤ ζ / (2 : ℝ) ^ h := by
        have hm := mul_le_mul_of_nonneg_left hη_Dh hden_pos.le
        have hrhs : ((2 * (h : ℝ) + 3) * ((h : ℝ) + 1)) *
            (ζ / ((2 : ℝ) ^ h * (2 * (h : ℝ) + 3) * ((h : ℝ) + 1))) = ζ / (2 : ℝ) ^ h := by
          field_simp
        rwa [hrhs] at hm
      exact (mul_lt_mul_of_pos_right hDh_lt hη_pos).trans_le h2
    push_cast
    calc
      (D_h : ℝ) * (Q : ℝ) ≤ (D_h : ℝ) * (η * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hQT (Nat.cast_nonneg D_h)
      _ = ((D_h : ℝ) * η) * (T : ℝ) := by ring
      _ < (ζ / (2 : ℝ) ^ h) * (T : ℝ) := mul_lt_mul_of_pos_right h1 hT_pos
  have h2d_eq : (ζ / (2 : ℝ) ^ d) * (T : ℝ) = 2 * ((ζ / (2 : ℝ) ^ h) * (T : ℝ)) := by
    have hpow_h : (2 : ℝ) ^ h = 2 * (2 : ℝ) ^ d := by
      have hh_eq : h = d + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [hh_eq, pow_succ']
    rw [hpow_h]
    field_simp
  have hDhQ_lt_S_real : ((D_h * Q : ℕ) : ℝ) < (S : ℝ) := by linarith
  have hDhQ_lt_S : D_h * Q < S := Nat.cast_lt.mp hDhQ_lt_S_real
  have hsub_lb : (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) := by
    rw [Nat.cast_sub hDhQ_lt_S.le]
    linarith
  let G : ℕ := S - (d + 1) * Q
  have hQ_dvd_G : (Q : ℤ) ∣ (G : ℤ) := by
    have hdvd_nat : Q ∣ G := Nat.dvd_sub (dvd_mul_right Q (M ^ d)) (dvd_mul_left Q (d + 1))
    exact Int.ofNat_dvd.mpr hdvd_nat
  let E : Fin (h - 1) → Finset ℤ := fun i ↦ digitBlockSet Q M i.val (R_set i)
  obtain ⟨hbase_cov, hbase_sub, hbase_card⟩ :=
    lem25_base hd2 hM2 hQ1 (fun i ↦ (hR_ne_sub i).1) (fun i ↦ (hR_ne_sub i).2)
  refine ⟨S, G, z₀, {0}, E, hDhQ_lt_S, rfl, hQ_dvd_G, hS_ub, hsub_lb,
    Finset.singleton_nonempty 0, ?_, ?_, ?_, ?_, ?_, ?_, Finset.card_singleton 0, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_Ico.mpr ⟨le_rfl, Nat.cast_pos.mpr hQ1⟩
  · intro i x hx
    have hsub := digitBlockSet_subset_Ico (hR_ne_sub i).2 hx
    obtain ⟨hx0, hlt⟩ := Finset.mem_Ico.mp hsub
    have hpow : (M : ℤ) ^ (i.val + 1) ≤ (M : ℤ) ^ d :=
      pow_le_pow_right₀ (by omega) i.is_lt
    have hS_int : (S : ℤ) = (Q : ℤ) * (M : ℤ) ^ d := by simp [S]
    exact Finset.mem_Ico.mpr ⟨hx0, lt_of_lt_of_le hlt
      (hS_int ▸ mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg Q))⟩
  · intro u hu hu_mod
    have h0_add : ({0} : Finset ℤ) + ∑ i : Fin d, E i = ∑ i : Fin d, E i := zero_add _
    rw [h0_add]
    refine hbase_cov u hu ?_
    rw [hR_sum u, sum_const_singleton_zmod d (f : ZMod (q j)), Finset.mem_singleton]
    have htz : t - z₀ ≡ (d : ℤ) * f [ZMOD (q j : ℤ)] := by
      have hsub := hhf.symm.sub hz₀_mod
      have hdf : (h : ℤ) * f - f = (d : ℤ) * f := by
        have : (h : ℤ) - 1 = (d : ℤ) := by omega
        calc
          (h : ℤ) * f - f = ((h : ℤ) - 1) * f := by ring
          _ = (d : ℤ) * f := by rw [this]
      rwa [hdf] at hsub
    have hudf : u ≡ (d : ℤ) * f [ZMOD (q j : ℤ)] := hu_mod.trans htz
    have hzmod := (ZMod.intCast_eq_intCast_iff u ((d : ℤ) * f) (q j)).mpr hudf
    simpa only [Int.cast_mul, Int.cast_natCast] using hzmod
  · have h0_add : ({0} : Finset ℤ) + ∑ i : Fin d, E i = ∑ i : Fin d, E i := zero_add _
    rwa [h0_add]
  · intro r_v hr_v
    rw [Finset.mem_singleton.mp hr_v, add_zero]
    exact ⟨hz₀_mod, hz₀_av⟩
  · intro i x hx
    have hmod_mem : x % (Q : ℤ) ∈ R_set i := digitBlockSet_mod_mem hQ1 (hR_ne_sub i).2 hx
    have hxz : x ≡ x % (Q : ℤ) [ZMOD (Q : ℤ)] := (Int.mod_modEq x (Q : ℤ)).symm
    have hzf : x % (Q : ℤ) ≡ f [ZMOD (q j : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ _ (q j)).mp (Finset.mem_singleton.mp (hR_mod_j i _ hmod_mem))
    exact mod_primeProd_transfer hj hxz hzf (hR_av i _ hmod_mem)
  · intro i
    have hcard_eq : (#(E i) : ℝ) = (M : ℝ) * (#(R_set i) : ℝ) := by
      exact_mod_cast hbase_card i
    have hqj_ge1 : (1 : ℝ) ≤ (q j : ℝ) := by
      have := hq.five_le hh2 (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hkN)
      exact_mod_cast (by omega : 1 ≤ q j)
    have hQq_le : (Q : ℝ) / (q j : ℝ) ≤ (Q : ℝ) := div_le_self hQ_pos.le hqj_ge1
    have hRi_ub : (#(R_set i) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (Q : ℝ) ^ (1 / (d : ℝ)) := by
      have hc := hR_card i
      have hS1 : (#(Sfam i) : ℝ) = 1 := by simp [Sfam]
      rw [hS1, mul_one] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hQq_le (by positivity)) (by positivity))
    have hprod_rpow : α * (Q : ℝ) ^ (1 / (d : ℝ)) ≤ (T : ℝ) ^ (1 / (d : ℝ)) := by
      dsimp only [α]
      rw [← Real.mul_rpow (by positivity) hQ_pos.le, div_mul_cancel₀ _ hQ_pos.ne']
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      nlinarith [hT_pos, hζ_le_half]
    rw [hcard_eq]
    calc
      (M : ℝ) * (#(R_set i) : ℝ)
          ≤ α * (Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (Q : ℝ) ^ (1 / (d : ℝ))) :=
        mul_le_mul hM_le hRi_ub (Nat.cast_nonneg _) hα_nn
      _ = Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (α * (Q : ℝ) ^ (1 / (d : ℝ))) := by ring
      _ ≤ Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_rpow (by positivity)

private lemma card_digitBlockSet_zero {Q M : ℕ} (hQ : 1 ≤ Q) {R : Finset ℤ}
    (hR : R ⊆ Finset.Ico 0 (Q : ℤ)) :
    #(digitBlockSet Q M 0 R) = M * #R := by
  let D : Finset ℤ := Finset.Ico 0 (M : ℤ)
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 + (Q : ℤ) * p.2
  have hF_eq : digitBlockSet Q M 0 R = (R ×ˢ D).image φ := by
    ext z
    simp only [mem_digitBlockSet, pow_zero, mul_one, Finset.mem_image, Finset.mem_product, D,
      Finset.mem_Ico, Prod.exists, φ]
    exact ⟨fun ⟨r, hr, d, hd0, hdM, h⟩ ↦ ⟨r, d, ⟨hr, hd0, hdM⟩, h.symm⟩,
      fun ⟨r, d, ⟨hr, hd0, hdM⟩, h⟩ ↦ ⟨r, hr, d, hd0, hdM, h.symm⟩⟩
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ
  have hinj : Set.InjOn φ (((R ×ˢ D : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
    rintro ⟨r₁, d₁⟩ h₁ ⟨r₂, d₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, D, Finset.mem_Ico] at h₁ h₂
    dsimp only [φ] at heq
    obtain ⟨hr₁0, hr₁Q⟩ := Finset.mem_Ico.mp (hR h₁.1)
    obtain ⟨hr₂0, hr₂Q⟩ := Finset.mem_Ico.mp (hR h₂.1)
    have hdvd : (Q : ℤ) ∣ r₁ - r₂ := ⟨d₂ - d₁, by linarith⟩
    have hr_eq : r₁ = r₂ :=
      sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩))
    subst hr_eq
    have hd_eq : d₁ = d₂ := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linarith : (Q : ℤ) * (d₁ - d₂) = 0)).resolve_left hQ_pos.ne')
    subst hd_eq
    rfl
  rw [hF_eq, Finset.card_image_of_injOn hinj, Finset.card_product]
  have hcardD : #D = M := by simp [D]
  rw [hcardD, mul_comm]

private lemma lem35_base_two {b N k j T : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {ρ R σ ζ η q₀ Cstar : ℝ}
    (hbounds : FixedParamBounds 2 b ρ R σ ζ η q₀ Cstar)
    {e q : ℕ → ℕ} (hq : PrimeGrowthSeq 2 q₀ Cstar N q)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (hT_large : 1 ≤ (ζ / (2 : ℝ) ^ 2) * (T : ℝ))
    {f t : ℤ} (hhf : (2 : ℤ) * f ≡ t [ZMOD (q j : ℤ)])
    (hf_ne : (f : ZMod (q j)) ≠ ((e j : ℤ) : ZMod (q j))) :
    let Q := primeProd q k
    let d := 2
    let D_h := 3 * (d + 1) + 2 * 2 * (2 + 1)
    ∃ (S G : ℕ) (cstar : ℤ) (R_V : Finset ℤ) (E : Fin 1 → Finset ℤ),
      D_h * Q < S ∧ G = S - (d + 1) * Q ∧ (Q : ℤ) ∣ (G : ℤ) ∧
      (S : ℝ) ≤ ζ * (T : ℝ) ∧
      (ζ / 2) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) ∧
      R_V.Nonempty ∧ R_V ⊆ Finset.Ico 0 (Q : ℤ) ∧
      (∀ i : Fin 1, E i ⊆ Finset.Ico 0 (S : ℤ)) ∧
      (∀ u ∈ Finset.Icc ((d : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)),
        u ≡ t - cstar [ZMOD (q j : ℤ)] → u ∈ R_V + ∑ i : Fin 1, E i) ∧
      (R_V + ∑ i : Fin 1, E i ⊆
        Finset.Icc 0 ((S : ℤ) + ((d : ℤ) - 1) * (Q : ℤ))) ∧
      (∀ r_v ∈ R_V, cstar + r_v ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (cstar + r_v ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      (∀ i : Fin 1, ∀ x ∈ E i, x ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      #R_V = 2 ^ (k - 1) ∧
      (∀ i : Fin 1, (#(E i) : ℝ) ≤ ζ * ((T : ℝ) / (q j : ℝ))) := by
  intro Q d D_h
  have hh2 : 2 ≤ 2 := le_rfl
  have hQ5 : 5 ≤ Q := five_le_primeProd_of_growth hh2 hk1 hkN hq
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hQ_pos_int : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ1
  have hfp := fixedParamBounds_iff.mp hbounds
  have hζ_pos : 0 < ζ := hfp.2.2.2.2.2.2.1
  have hη1000 : η ≤ ζ / 1000 :=
    (le_min_iff.mp (le_min_iff.mp hfp.2.2.2.2.2.2.2.2.2.1).2).2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < (ζ / (2 : ℝ) ^ 2) * (T : ℝ) := lt_of_lt_of_le zero_lt_one hT_large
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨R_V, R_U, ⟨hRV_ne, _, hRV_sub, hRU_sub⟩, ⟨hRV_mod, hRU_mod⟩,
    ⟨hRV_av, hRU_av⟩, hRVU_sum, ⟨hRV_card, hRU_card⟩⟩ :=
    lem27_two_singleton hh2 hk1 hkN hj hq hf_ne
  let M : ℕ := ⌊ζ * (T : ℝ) / (Q : ℝ)⌋₊
  let S : ℕ := Q * M
  have hdiv_nn : 0 ≤ ζ * (T : ℝ) / (Q : ℝ) := by positivity
  have hM_le : (M : ℝ) ≤ ζ * (T : ℝ) / (Q : ℝ) := Nat.floor_le hdiv_nn
  have hS_cast : (S : ℝ) = (Q : ℝ) * (M : ℝ) := by simp [S]
  have hS_ub : (S : ℝ) ≤ ζ * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM_le hQ_pos.le
    rwa [← hS_cast, mul_div_cancel₀ _ hQ_pos.ne'] at hmul
  have hS_gt : ζ * (T : ℝ) - (Q : ℝ) < (S : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ζ * (T : ℝ) / (Q : ℝ))
    have hmul := mul_lt_mul_of_pos_left hlt hQ_pos
    rw [mul_div_cancel₀ _ hQ_pos.ne', mul_add, mul_one, ← hS_cast] at hmul
    linarith
  have hDh_val : D_h = 21 := by decide
  have hDhQ_lt_S_real : ((D_h * Q : ℕ) : ℝ) < (S : ℝ) := by
    rw [hDh_val]
    push_cast
    have h22Q : 22 * (Q : ℝ) ≤ 22 * (η * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hQT (by norm_num)
    have h22η : 22 * (η * (T : ℝ)) ≤ (22 / 1000) * (ζ * (T : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hη1000 hT_pos.le
      linarith
    have hζT_ge4 : 4 ≤ ζ * (T : ℝ) := by linarith
    linarith
  have hDhQ_lt_S : D_h * Q < S := Nat.cast_lt.mp hDhQ_lt_S_real
  have hsub_lb : (ζ / 2) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) := by
    rw [Nat.cast_sub hDhQ_lt_S.le, hDh_val]
    push_cast
    have h22Q : 22 * (Q : ℝ) ≤ 22 * (η * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hQT (by norm_num)
    have h22η : 22 * (η * (T : ℝ)) ≤ (22 / 1000) * (ζ * (T : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hη1000 hT_pos.le
      linarith
    linarith
  let G : ℕ := S - (d + 1) * Q
  have hQ_dvd_G : (Q : ℤ) ∣ (G : ℤ) := by
    have hdvd_nat : Q ∣ G := Nat.dvd_sub (dvd_mul_right Q M) (dvd_mul_left Q (d + 1))
    exact Int.ofNat_dvd.mpr hdvd_nat
  let E : Fin 1 → Finset ℤ := fun _ ↦ digitBlockSet Q M 0 R_U
  have hE0_sub : digitBlockSet Q M 0 R_U ⊆ Finset.Ico 0 (S : ℤ) := by
    have hsub := digitBlockSet_subset_Ico (M := M) (i := 0) hRU_sub
    simpa only [zero_add, pow_one, S, Nat.cast_mul] using hsub
  refine ⟨S, G, 0, R_V, E, hDhQ_lt_S, rfl, hQ_dvd_G, hS_ub, hsub_lb, hRV_ne, hRV_sub,
    fun _ ↦ hE0_sub, ?_, ?_, ?_, ?_, hRV_card, ?_⟩
  · intro u hu hu_mod
    rw [Fin.sum_univ_one]
    change u ∈ R_V + digitBlockSet Q M 0 R_U
    rw [sub_zero] at hu_mod
    have hu_2f : (u : ZMod (q j)) = (f : ZMod (q j)) + (f : ZMod (q j)) := by
      have h1 : u ≡ (2 : ℤ) * f [ZMOD (q j : ℤ)] := hu_mod.trans hhf.symm
      have h2 := (ZMod.intCast_eq_intCast_iff u ((2 : ℤ) * f) (q j)).mpr h1
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod (q j)) = 1 + 1 by norm_num, add_mul, one_mul] at h2
      exact h2
    have hu_img := (hRVU_sum u).mpr hu_2f
    obtain ⟨w, hw_mem, hwu⟩ := Finset.mem_image.mp hu_img
    obtain ⟨r_v, hr_v, r_u, hr_u, rfl⟩ := Finset.mem_add.mp hw_mem
    obtain ⟨hrv0, hrvQ⟩ := Finset.mem_Ico.mp (hRV_sub hr_v)
    obtain ⟨hru0, hruQ⟩ := Finset.mem_Ico.mp (hRU_sub hr_u)
    obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu
    have hdvd : (Q : ℤ) ∣ u - (r_v + r_u) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (r_v + r_u) u Q).mp hwu
    let v : ℤ := (u - (r_v + r_u)) / (Q : ℤ)
    have hv_mul : (Q : ℤ) * v = u - (r_v + r_u) := Int.mul_ediv_cancel' hdvd
    have hv_nn : 0 ≤ v := by
      have hd_val : (d : ℤ) = 2 := rfl
      rw [hd_val] at hu_lo
      exact Int.ediv_nonneg (by linarith) hQ_pos_int.le
    have hv_lt : v < (M : ℤ) := by
      have hS_int : (S : ℤ) = (Q : ℤ) * (M : ℤ) := by simp [S]
      exact lt_of_mul_lt_mul_left (by linarith : (Q : ℤ) * v < (Q : ℤ) * (M : ℤ)) hQ_pos_int.le
    have he_mem : r_u + (Q : ℤ) * (M : ℤ) ^ 0 * v ∈ digitBlockSet Q M 0 R_U :=
      mem_digitBlockSet.mpr ⟨r_u, hr_u, v, hv_nn, hv_lt, rfl⟩
    have hu_eq : u = r_v + (r_u + (Q : ℤ) * (M : ℤ) ^ 0 * v) := by
      rw [pow_zero, mul_one, hv_mul]
      ring
    exact hu_eq ▸ Finset.add_mem_add hr_v he_mem
  · intro y hy
    rw [Fin.sum_univ_one] at hy
    obtain ⟨r_v, hr_v, e_0, he_0, rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨hrv0, hrvQ⟩ := Finset.mem_Ico.mp (hRV_sub hr_v)
    obtain ⟨he0, heS⟩ := Finset.mem_Ico.mp (hE0_sub he_0)
    have hd_val : (d : ℤ) = 2 := rfl
    rw [hd_val]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro r_v hr_v
    rw [zero_add]
    exact ⟨(ZMod.intCast_eq_intCast_iff r_v f (q j)).mp (hRV_mod r_v hr_v), hRV_av r_v hr_v⟩
  · intro _ x hx
    have hmod_mem : x % (Q : ℤ) ∈ R_U := digitBlockSet_mod_mem hQ1 hRU_sub hx
    have hxz : x ≡ x % (Q : ℤ) [ZMOD (Q : ℤ)] := (Int.mod_modEq x (Q : ℤ)).symm
    have hzf : x % (Q : ℤ) ≡ f [ZMOD (q j : ℤ)] :=
      (ZMod.intCast_eq_intCast_iff _ f (q j)).mp (hRU_mod _ hmod_mem)
    exact mod_primeProd_transfer hj hxz hzf (hRU_av _ hmod_mem)
  · intro _
    change (#(digitBlockSet Q M 0 R_U) : ℝ) ≤ ζ * ((T : ℝ) / (q j : ℝ))
    rw [card_digitBlockSet_zero hQ1 hRU_sub, Nat.cast_mul]
    have hqj_pos : (0 : ℝ) < (q j : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide)
        (hq.five_le hh2 (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hkN)))
    have hRU_real : (#R_U : ℝ) ≤ (Q : ℝ) / (q j : ℝ) := by
      have hc : (#R_U : ℝ) ≤ ((Q / q j : ℕ) : ℝ) := by exact_mod_cast hRU_card
      exact hc.trans Nat.cast_div_le
    calc
      (M : ℝ) * (#R_U : ℝ) ≤ (ζ * (T : ℝ) / (Q : ℝ)) * ((Q : ℝ) / (q j : ℝ)) :=
        mul_le_mul hM_le hRU_real (Nat.cast_nonneg _) hdiv_nn
      _ = ζ * ((T : ℝ) / (q j : ℝ)) := by field_simp

private lemma lem35_base_blocks {h b N k j T : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {ρ R σ ζ η q₀ Cstar : ℝ}
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (hT_large : 1 ≤ (ζ / (2 : ℝ) ^ h) * (T : ℝ))
    {f t : ℤ} (hhf : (h : ℤ) * f ≡ t [ZMOD (q j : ℤ)])
    (hf_ne : (f : ZMod (q j)) ≠ ((e j : ℤ) : ZMod (q j))) :
    let Q := primeProd q k
    let d := if h = 2 then 2 else h - 1
    let D_h := 3 * (d + 1) + 2 * h * (h + 1)
    ∃ (S G : ℕ) (cstar : ℤ) (R_V : Finset ℤ) (E : Fin (h - 1) → Finset ℤ),
      1 ≤ d ∧ D_h * Q < S ∧ G = S - (d + 1) * Q ∧ (Q : ℤ) ∣ (G : ℤ) ∧
      (S : ℝ) ≤ ζ * (T : ℝ) ∧
      (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) ∧
      (h = 2 → (ζ / 2) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ)) ∧
      R_V.Nonempty ∧ R_V ⊆ Finset.Ico 0 (Q : ℤ) ∧
      (∀ i : Fin (h - 1), E i ⊆ Finset.Ico 0 (S : ℤ)) ∧
      (∀ u ∈ Finset.Icc ((d : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)),
        u ≡ t - cstar [ZMOD (q j : ℤ)] → u ∈ R_V + ∑ i : Fin (h - 1), E i) ∧
      (R_V + ∑ i : Fin (h - 1), E i ⊆
        Finset.Icc 0 ((S : ℤ) + ((d : ℤ) - 1) * (Q : ℤ))) ∧
      (∀ r_v ∈ R_V, cstar + r_v ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (cstar + r_v ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      (∀ i : Fin (h - 1), ∀ x ∈ E i, x ≡ f [ZMOD (q j : ℤ)] ∧
        ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      (3 ≤ h → #R_V = 1 ∧ ∀ i : Fin (h - 1), (#(E i) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ))) ∧
      (h = 2 → #R_V = 2 ^ (k - 1) ∧
        ∀ i : Fin (h - 1), (#(E i) : ℝ) ≤ ζ * ((T : ℝ) / (q j : ℝ))) := by
  intro Q d D_h
  by_cases hh2_eq : h = 2
  · subst hh2_eq
    have hd_eq : d = 2 := rfl
    obtain ⟨S, G, cstar, R_V, E, hDhQ, hG, hQdvd, hS_ub, hsub_lb2, hRV_ne, hRV_sub, hE_sub,
      hcov, hsum_sub, hRV_mod, hE_mod, hRV_card, hE_card⟩ :=
      lem35_base_two hk1 hkN hj hbounds hq hQT hT_large hhf hf_ne
    have hζ_pos : 0 < ζ := (fixedParamBounds_iff.mp hbounds).2.2.2.2.2.2.1
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hsub_lb_gen : (ζ / (2 : ℝ) ^ 2) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) := by
      have hle : (ζ / (2 : ℝ) ^ 2) * (T : ℝ) ≤ (ζ / 2) * (T : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hT_nn
      exact hle.trans hsub_lb2
    exact ⟨S, G, cstar, R_V, E, by decide, hDhQ, hG, hQdvd, hS_ub, hsub_lb_gen,
      fun _ ↦ hsub_lb2, hRV_ne, hRV_sub, hE_sub, hcov, hsum_sub, hRV_mod, hE_mod,
      fun hh3 ↦ absurd hh3 (by decide), fun _ ↦ ⟨hRV_card, hE_card⟩⟩
  · have hh3 : 3 ≤ h := by omega
    obtain ⟨S, G, cstar, R_V, E, hDhQ, hG, hQdvd, hS_ub, hsub_lb, hRV_ne, hRV_sub, hE_sub,
      hcov, hsum_sub, hRV_mod, hE_mod, hRV_card, hE_card⟩ :=
      lem35_base_ge_three hh3 hk1 hkN hj hbounds hq hQT hT_large hhf hf_ne
    dsimp only [D_h, d]
    simp only [hh2_eq, ↓reduceIte]
    exact ⟨S, G, cstar, R_V, E, by omega, hDhQ, hG, hQdvd, hS_ub, hsub_lb,
      False.elim, hRV_ne, hRV_sub, hE_sub, hcov, hsum_sub, hRV_mod, hE_mod,
      fun _ ↦ ⟨hRV_card, hE_card⟩, False.elim⟩

/-! ### 3. Block-Interval Shifts, Margin Estimates, and Subinterval Isolation -/

private lemma int_mem_Icc_margin_of_abs_le {c w : ℝ} {h Q : ℕ} (hQ : 1 ≤ Q) {x : ℤ}
    (hx : |(x : ℝ) - c| ≤ w - ((h : ℝ) + 3) * (Q : ℝ)) :
    x ∈ Finset.Icc (⌈c - w⌉ + ((h : ℤ) + 2) * (Q : ℤ))
      (⌊c + w⌋ - ((h : ℤ) + 2) * (Q : ℤ)) := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  have hQ1_r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hceil := Int.ceil_lt_add_one (c - w)
  have hfloor := Int.sub_one_lt_floor (c + w)
  have hlo_r : (((⌈c - w⌉ + ((h : ℤ) + 2) * (Q : ℤ) : ℤ)) : ℝ) < (x : ℝ) := by
    push_cast
    linarith
  have hhi_r : (x : ℝ) < (((⌊c + w⌋ - ((h : ℤ) + 2) * (Q : ℤ) : ℤ)) : ℝ) := by
    push_cast
    linarith
  exact Finset.mem_Icc.mpr ⟨(Int.cast_lt.mp hlo_r).le, (Int.cast_lt.mp hhi_r).le⟩

private lemma add_mem_sum_fin_singleton_shift {p : ℕ} (H : Fin p → ℤ) (E : Fin p → Finset ℤ) :
    ∀ {z : ℤ}, z ∈ ∑ i : Fin p, E i →
      (∑ i : Fin p, H i) + z ∈ ∑ i : Fin p, (({H i} : Finset ℤ) + E i) := by
  induction p with
  | zero => simp
  | succ n ih =>
    intro z hz
    rw [Fin.sum_univ_castSucc] at hz ⊢
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hz
    rw [Fin.sum_univ_castSucc]
    have hrearr : (∑ x : Fin n, H x.castSucc + H (Fin.last n)) + (z₁ + z₂) =
        (∑ x : Fin n, H x.castSucc + z₁) + (H (Fin.last n) + z₂) := by ring
    rw [hrearr]
    exact Finset.add_mem_add
      (ih (fun i ↦ H i.castSucc) (fun i ↦ E i.castSucc) hz₁)
      (Finset.add_mem_add (Finset.mem_singleton_self _) hz₂)

private lemma mem_sum_fin_add_singleton_shift {p : ℕ} (H : Fin p → ℤ) (E : Fin p → Finset ℤ) :
    ∀ {z : ℤ}, z ∈ ∑ i : Fin p, (({H i} : Finset ℤ) + E i) →
      z - ∑ i : Fin p, H i ∈ ∑ i : Fin p, E i := by
  induction p with
  | zero => simp
  | succ n ih =>
    intro z hz
    rw [Fin.sum_univ_castSucc] at hz ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨h_last, hh_sing, e_last, he_last, rfl⟩ := Finset.mem_add.mp hv
    rw [Finset.mem_singleton.mp hh_sing, Fin.sum_univ_castSucc]
    have hsplit : u + (H (Fin.last n) + e_last) - (∑ x : Fin n, H x.castSucc + H (Fin.last n)) =
        (u - ∑ x : Fin n, H x.castSucc) + e_last := by ring
    rw [hsplit]
    exact Finset.add_mem_add
      (ih (fun i ↦ H i.castSucc) (fun i ↦ E i.castSucc) hu) he_last

private lemma lem35_scale_margins {h b S G Q T : ℕ} {ρ R σ ζ η q₀ Cstar L : ℝ} (hh : 2 ≤ h)
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) (hL1 : 1 ≤ L) (hTL : (T : ℝ) ≤ σ * L)
    (hQT : (Q : ℝ) ≤ η * (T : ℝ)) (hS_ub : (S : ℝ) ≤ ζ * (T : ℝ)) (hG_le_S : G ≤ S)
    (hL_win : 8 / paramEps ρ < L) :
    paramEps ρ * L + (S : ℝ) + (2 * (h : ℝ) + 3) * (Q : ℝ) ≤ ρ * L / 2 ∧
      6 * G < #(windowK ρ L) ∧ (T : ℝ) ≤ L := by
  have hfp := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfp.2.1
  have hσ_pos : 0 < σ := hfp.2.2.2.2.1
  have hσ_lt : σ < paramEps ρ / (100 * (h : ℝ)) := hfp.2.2.2.2.2.1
  have hζ_pos : 0 < ζ := hfp.2.2.2.2.2.2.1
  have hζ_half : ζ ≤ 1 / 2 := (le_min_iff.mp hfp.2.2.2.2.2.2.2.1).1
  have hζ_eps : ζ ≤ paramEps ρ / (24 * σ) :=
    (le_min_iff.mp (le_min_iff.mp hfp.2.2.2.2.2.2.2.1).2).1
  have hη_pos : 0 < η := hfp.2.2.2.2.2.2.2.2.1
  have hη_rho : η ≤ ρ / (8 * (2 * (h : ℝ) + 3) * σ) :=
    (le_min_iff.mp hfp.2.2.2.2.2.2.2.2.2.2.1).2
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hh2_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hσ_small : σ < paramEps ρ / 200 :=
    hσ_lt.trans_le (div_le_div_of_nonneg_left hε_pos.le (by norm_num) (by linarith))
  have hS_L : (S : ℝ) ≤ (paramEps ρ / 400) * L := by
    calc
      (S : ℝ) ≤ ζ * (T : ℝ) := hS_ub
      _ ≤ (1 / 2) * (σ * L) := mul_le_mul hζ_half hTL (Nat.cast_nonneg T) (by norm_num)
      _ ≤ (1 / 2) * ((paramEps ρ / 200) * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσ_small.le hL_pos.le) (by norm_num)
      _ = (paramEps ρ / 400) * L := by ring
  have hQ_L : (2 * (h : ℝ) + 3) * (Q : ℝ) ≤ (ρ / 8) * L := by
    have h1 : (2 * (h : ℝ) + 3) * η * σ ≤ ρ / 8 := by
      have hm := mul_le_mul_of_nonneg_left hη_rho
        (by positivity : (0 : ℝ) ≤ (2 * (h : ℝ) + 3) * σ)
      have hrhs : ((2 * (h : ℝ) + 3) * σ) * (ρ / (8 * (2 * (h : ℝ) + 3) * σ)) = ρ / 8 := by
        field_simp
      rw [hrhs] at hm; linarith
    calc
      (2 * (h : ℝ) + 3) * (Q : ℝ) ≤ (2 * (h : ℝ) + 3) * (η * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hQT (by positivity)
      _ ≤ (2 * (h : ℝ) + 3) * (η * (σ * L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hη_pos.le) (by positivity)
      _ = ((2 * (h : ℝ) + 3) * η * σ) * L := by ring
      _ ≤ (ρ / 8) * L := mul_le_mul_of_nonneg_right h1 hL_pos.le
  have hmargin : paramEps ρ * L + (S : ℝ) + (2 * (h : ℝ) + 3) * (Q : ℝ) ≤ ρ * L / 2 := by
    rw [paramEps_def] at hS_L ⊢; linarith [mul_pos hρ_pos hL_pos]
  have hK_len : 6 * G < #(windowK ρ L) := by
    have hlow := card_intInterval_lower
      ((blockOmega - paramEps ρ / 4) * L) ((blockOmega + paramEps ρ / 4) * L)
    rw [← windowK_def] at hlow
    have hζσ : 6 * ζ * σ ≤ paramEps ρ / 4 := by
      have hm := mul_le_mul_of_nonneg_right hζ_eps (by positivity : 0 ≤ 6 * σ)
      have hrhs : (paramEps ρ / (24 * σ)) * (6 * σ) = paramEps ρ / 4 := by field_simp; ring
      linarith
    have h6G_real : ((6 * G : ℕ) : ℝ) ≤ (paramEps ρ / 4) * L := by
      push_cast
      calc
        6 * (G : ℝ) ≤ 6 * (S : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 6 hG_le_S
        _ ≤ 6 * (ζ * (T : ℝ)) := mul_le_mul_of_nonneg_left hS_ub (by norm_num)
        _ ≤ 6 * (ζ * (σ * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTL hζ_pos.le) (by norm_num)
        _ = (6 * ζ * σ) * L := by ring
        _ ≤ (paramEps ρ / 4) * L := mul_le_mul_of_nonneg_right hζσ hL_pos.le
    have hm8 := mul_lt_mul_of_pos_left hL_win (by positivity : 0 < paramEps ρ / 4)
    have hlhs : (paramEps ρ / 4) * (8 / paramEps ρ) = 2 := by field_simp; ring
    exact Nat.cast_lt.mp (by linarith : ((6 * G : ℕ) : ℝ) < (#(windowK ρ L) : ℝ))
  have hTL_one : (T : ℝ) ≤ L := by
    have hder := hbounds.derived_bounds hh
    have hW_lt : paramW ρ < 1 / 2 := hder.2.2.2.2.2.1 ▸ hder.2.2.2.2.2.2.1
    rw [paramW_def, blockOmega_def] at hW_lt
    have hσ1 : σ ≤ 1 := by linarith
    exact hTL.trans (mul_le_of_le_one_left hL_pos.le hσ1)
  exact ⟨hmargin, hK_len, hTL_one⟩

private lemma lem35_active_card_bound {h M_card G T : ℕ} {ρ ζ L : ℝ}
    (hρ_pos : 0 < ρ) (hζ_pos : 0 < ζ) (hL1 : 1 ≤ L) (hT_pos : (0 : ℝ) < (T : ℝ))
    (hTL_one : (T : ℝ) ≤ L) (hG1 : 1 ≤ G)
    (hG_lb : (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ (G : ℝ))
    (hM_ub : (M_card : ℝ) ≤ 2 + (#(windowJ ρ L) : ℝ) / (G : ℝ)) :
    (M_card : ℝ) ≤ (2 + (2 * paramEps ρ + 1) * (2 : ℝ) ^ h / ζ) * (L / (T : ℝ)) := by
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hJ_card : (#(windowJ ρ L) : ℝ) ≤ (2 * paramEps ρ + 1) * L := by
    rw [windowJ_def]
    have hle : (blockOmega - paramEps ρ) * L ≤ (blockOmega + paramEps ρ) * L :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [card_intInterval_upper hle]
  have hG_pos_r : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG1
  have h1_le_LT : 1 ≤ L / (T : ℝ) := (le_div_iff₀ hT_pos).mpr (by linarith)
  have hJ_div_G : (#(windowJ ρ L) : ℝ) / (G : ℝ) ≤
      ((2 * paramEps ρ + 1) * (2 : ℝ) ^ h / ζ) * (L / (T : ℝ)) := by
    calc
      (#(windowJ ρ L) : ℝ) / (G : ℝ)
          ≤ ((2 * paramEps ρ + 1) * L) / (G : ℝ) := div_le_div_of_nonneg_right hJ_card hG_pos_r.le
      _ ≤ ((2 * paramEps ρ + 1) * L) / ((ζ / (2 : ℝ) ^ h) * (T : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lb
      _ = ((2 * paramEps ρ + 1) * (2 : ℝ) ^ h / ζ) * (L / (T : ℝ)) := by field_simp
  linarith

private lemma lem35_shifted_isolation {h b N k j T : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {ρ R σ ζ η q₀ Cstar L : ℝ}
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar)
    {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (hL1 : 1 ≤ L) (hTL : (T : ℝ) ≤ σ * L)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ))
    (hT_large : 1 ≤ (ζ / (2 : ℝ) ^ h) * (T : ℝ))
    (hL_win : 8 / paramEps ρ < L)
    {r t : ℤ} (hr : r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)])
    (ht : t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)]) :
    let f : ℤ := (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ)
    let C_M : ℝ := 2 + (2 * paramEps ρ + 1) * (2 : ℝ) ^ h / ζ
    ∃ (uJ₀ vJ₀ uJ₁ vJ₁ : ℤ) (V : Finset ℤ) (U : Fin (h - 1) → Finset ℤ),
      let J₀ : Finset ℤ := Finset.Icc uJ₀ vJ₀
      let J₁ : Finset ℤ := Finset.Icc uJ₁ vJ₁
      (uJ₀ ≤ uJ₁ ∧ uJ₁ ≤ vJ₁ ∧ vJ₁ ≤ vJ₀ ∧ J₁ ⊆ J₀ ∧ J₀ ⊆ windowK ρ L) ∧
      (V ⊆ blockIntInterval h b ρ L (blockC h b) ∧
        ∀ i : Fin (h - 1), U i ⊆ blockIntInterval h b ρ L (blockO h b i.val)) ∧
      ((ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ (#J₁ : ℝ) ∧ (#J₁ : ℝ) ≤ (#J₀ : ℝ) ∧
        (#J₀ : ℝ) ≤ ζ * (T : ℝ) + 1 ∧
        (h = 2 → (ζ / 2) * (T : ℝ) ≤ (#J₁ : ℝ))) ∧
      (∀ n ∈ windowJ ρ L \ J₀, n ≡ t [ZMOD (q j : ℤ)] →
        n ∈ V + ∑ i : Fin (h - 1), U i) ∧
      Disjoint J₁ (V + ∑ i : Fin (h - 1), U i) ∧
      ((∀ x ∈ V, AvoidsPrefixResidues N k e q L x) ∧
        ∀ i : Fin (h - 1), ∀ x ∈ U i, AvoidsPrefixResidues N k e q L x) ∧
      ((∀ x ∈ V, x ≡ f [ZMOD (q j : ℤ)]) ∧
        ∀ i : Fin (h - 1), ∀ x ∈ U i, x ≡ f [ZMOD (q j : ℤ)]) ∧
      (3 ≤ h → ((∑ i : Fin (h - 1), #(U i) : ℕ) : ℝ) ≤
          ((h : ℝ) * ((2 * h + 3 : ℕ) : ℝ) * Real.exp ((2 : ℝ) ^ (-10 : ℝ))) *
            (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) ∧
        (#V : ℝ) ≤ ((2 * h + 3 : ℕ) : ℝ) * C_M * (L / (T : ℝ))) ∧
      (h = 2 → (∀ i : Fin (h - 1), (#(U i) : ℝ) ≤ (7 * ζ) * ((T : ℝ) / (q j : ℝ))) ∧
        (#V : ℝ) ≤ (7 * C_M) * ((2 : ℝ) ^ k * L / (T : ℝ))) := by
  intro f C_M
  let Q : ℕ := primeProd q k
  have hQ5 : 5 ≤ Q := five_le_primeProd_of_growth hh hk1 hkN hq
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hfp := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfp.2.1
  have hζ_pos : 0 < ζ := hfp.2.2.2.2.2.2.1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < (ζ / (2 : ℝ) ^ h) * (T : ℝ) := lt_of_lt_of_le zero_lt_one hT_large
    exact pos_of_mul_pos_right this (by positivity)
  have hqj_gt_q0 : q₀ < (q j : ℝ) :=
    (primeGrowthSeq_iff.mp hq).2.2.1 j (Finset.Icc_subset_Icc_right hkN hj)
  obtain ⟨hhf_mod, hf_ne, _⟩ :=
    lem35_f_cong_props hh hbounds.ten_mul_sq_shiftBase_lt_q0 hqj_gt_q0 hr ht
  let d : ℕ := if h = 2 then 2 else h - 1
  let D_h : ℕ := 3 * (d + 1) + 2 * h * (h + 1)
  obtain ⟨S, G, cstar, R_V, E, hd1, hDhQ_lt_S, hG_def, hQ_dvd_G, hS_ub, hsub_lb, hsub_lb2,
    _, hRV_sub, hE_sub, hbase_cov, hbase_sub, hRV_mod, hE_mod, hcard_ge3, hcard_eq2⟩ :=
    lem35_base_blocks hh hk1 hkN hj hbounds hq hQT hT_large hhf_mod hf_ne
  change 1 ≤ d at hd1
  change D_h * Q < S at hDhQ_lt_S
  change G = S - (d + 1) * Q at hG_def
  change (Q : ℤ) ∣ (G : ℤ) at hQ_dvd_G
  change (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) at hsub_lb
  change h = 2 → (ζ / 2) * (T : ℝ) ≤ ((S - D_h * Q : ℕ) : ℝ) at hsub_lb2
  have hG_le_S : G ≤ S := hG_def ▸ Nat.sub_le S _
  obtain ⟨hmargin_half, hK_len_win, hTL_one⟩ :=
    lem35_scale_margins hh hbounds hL1 hTL hQT hS_ub hG_le_S hL_win
  let cO : Fin (h - 1) → ℝ := fun i ↦ blockAlpha h b * (blockO h b i.val : ℝ) * L
  let cC : ℝ := blockAlpha h b * (blockC h b : ℝ) * L
  let H : Fin (h - 1) → ℤ := fun i ↦ (Q : ℤ) * ⌊cO i / (Q : ℝ)⌋
  have hH_abs : ∀ i : Fin (h - 1), |(H i : ℝ) - cO i| ≤ (Q : ℝ) := fun i ↦ by
    have hfl_le : ⌊cO i / (Q : ℝ)⌋ ≤ cO i / (Q : ℝ) := Int.floor_le _
    have hfl_gt : cO i / (Q : ℝ) - 1 < ⌊cO i / (Q : ℝ)⌋ := Int.sub_one_lt_floor _
    have hmul_le := (mul_le_mul_of_nonneg_left hfl_le hQ_pos.le).trans_eq
      (mul_div_cancel₀ (cO i) hQ_pos.ne')
    have hmul_gt := mul_lt_mul_of_pos_left hfl_gt hQ_pos
    rw [mul_sub, mul_div_cancel₀ (cO i) hQ_pos.ne', mul_one] at hmul_gt
    have hHi_cast : (H i : ℝ) = (Q : ℝ) * (⌊cO i / (Q : ℝ)⌋ : ℝ) := by simp [H]
    rw [hHi_cast, abs_le]; exact ⟨by linarith, by linarith⟩
  let Hstar : ℤ := ∑ i : Fin (h - 1), H i
  have hQ_dvd_Hstar : (Q : ℤ) ∣ Hstar := Finset.dvd_sum fun i _ ↦ dvd_mul_right (Q : ℤ) _
  have hHstar_abs : |(Hstar : ℝ) - ∑ i : Fin (h - 1), cO i| ≤ ((h - 1 : ℕ) : ℝ) * (Q : ℝ) := by
    have hdiff : (Hstar : ℝ) - ∑ i : Fin (h - 1), cO i =
        ∑ i : Fin (h - 1), ((H i : ℝ) - cO i) := by
      dsimp only [Hstar]; rw [Int.cast_sum, Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ i : Fin (h - 1), ((H i : ℝ) - cO i)|
          ≤ ∑ i : Fin (h - 1), |(H i : ℝ) - cO i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (h - 1), (Q : ℝ) := Finset.sum_le_sum fun i _ ↦ hH_abs i
      _ = ((h - 1 : ℕ) : ℝ) * (Q : ℝ) := by simp [Finset.sum_const]
  have hcC_add_cO : cC + ∑ i : Fin (h - 1), cO i = blockOmega * L := by
    have hsum_range : ∑ i : Fin (h - 1), cO i =
        (∑ i ∈ Finset.range (h - 1), blockAlpha h b * (blockO h b i : ℝ)) * L := by
      rw [Finset.sum_mul]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ blockAlpha h b * (blockO h b i : ℝ) * L) (h - 1)
    dsimp only [cC]
    rw [hsum_range, ← add_mul, blockAlpha_blockC_add_sum_blockO hh]
  let Utilde : Fin (h - 1) → Finset ℤ := fun i ↦ ({H i} : Finset ℤ) + E i
  let c_m : ℤ → ℤ := fun m ↦ cstar + m * (G : ℤ)
  let Vtilde_m : ℤ → Finset ℤ := fun m ↦ ({c_m m} : Finset ℤ) + R_V
  let bstar : ℤ := cstar + Hstar + (d : ℤ) * (Q : ℤ)
  let uJ : ℤ := ⌈(blockOmega - paramEps ρ) * L⌉
  let vJ : ℤ := ⌊(blockOmega + paramEps ρ) * L⌋
  let uK : ℤ := ⌈(blockOmega - paramEps ρ / 4) * L⌉
  let vK : ℤ := ⌊(blockOmega + paramEps ρ / 4) * L⌋
  have hwinJ_eq : windowJ ρ L = Finset.Icc uJ vJ := by rw [windowJ_def, intInterval_def]
  have hwinK_eq : windowK ρ L = Finset.Icc uK vK := by rw [windowK_def, intInterval_def]
  have huJ_le_uK : uJ ≤ uK := Int.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hvK_le_vJ : vK ≤ vJ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hK_len : 6 * G < #(Finset.Icc uK vK) := hwinK_eq ▸ hK_len_win
  have hK_ne : uK ≤ vK := Finset.nonempty_Icc.mp (Finset.card_pos.mp (by omega))
  let Δ : ℕ := h * (h + 1) * Q
  have h2d1_lt_G : 2 * (d + 1) * Q + 2 * Δ < G := by
    have hsum_Dh : (d + 1) * Q + (2 * (d + 1) * Q + 2 * Δ) = D_h * Q := by
      dsimp only [Δ, D_h]; ring
    rw [hG_def]; omega
  have hG1 : 1 ≤ G := by omega
  have hG_int : (G : ℤ) = (S : ℤ) - ((d : ℤ) + 1) * (Q : ℤ) := by
    have hd1_Dh : d + 1 ≤ D_h := by dsimp only [D_h]; omega
    have hle : (d + 1) * Q ≤ S := le_trans (Nat.mul_le_mul_right Q hd1_Dh) hDhQ_lt_S.le
    rw [hG_def, Nat.cast_sub hle]; push_cast; ring
  have hUtilde_margin : ∀ i : Fin (h - 1),
      Utilde i ⊆ Finset.Icc (⌈cO i - ρ * L⌉ + ((h : ℤ) + 2) * (Q : ℤ))
        (⌊cO i + ρ * L⌋ - ((h : ℤ) + 2) * (Q : ℤ)) := by
    intro i x hx
    obtain ⟨h_val, hh_sing, e_i, he_i, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hh_sing]
    obtain ⟨he0, heS⟩ := Finset.mem_Ico.mp (hE_sub i he_i)
    have he_abs : |(e_i : ℝ)| ≤ (S : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast he0)]
      exact_mod_cast heS.le
    refine int_mem_Icc_margin_of_abs_le hQ1 ?_
    have hsplit : (((H i + e_i : ℤ)) : ℝ) - cO i = ((H i : ℝ) - cO i) + (e_i : ℝ) := by
      push_cast; ring
    rw [hsplit]
    have htri := (abs_add_le ((H i : ℝ) - cO i) (e_i : ℝ)).trans (add_le_add (hH_abs i) he_abs)
    have hh_nn : (0 : ℝ) ≤ (h : ℝ) * (Q : ℝ) := by positivity
    linarith [mul_pos hρ_pos (by linarith : 0 < L), mul_pos hε_pos (by linarith : 0 < L)]
  let ℳ : Finset ℤ := lem29_activeIndices G bstar uJ vJ
  have hVtilde_m_margin : ∀ m ∈ ℳ,
      Vtilde_m m ⊆ Finset.Icc (⌈cC - ρ * L⌉ + ((h : ℤ) + 2) * (Q : ℤ))
        (⌊cC + ρ * L⌋ - ((h : ℤ) + 2) * (Q : ℤ)) := by
    intro m hm x hx
    obtain ⟨n, hn_inter⟩ := (mem_lem29_activeIndices hG1).mp hm
    obtain ⟨hn_Im, hn_J⟩ := Finset.mem_inter.mp hn_inter
    rw [← hwinJ_eq] at hn_J
    obtain ⟨hnJ_lo, hnJ_hi⟩ := mem_windowJ.mp hn_J
    have hn_abs : |(n : ℝ) - blockOmega * L| ≤ paramEps ρ * L :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Im
    let u : ℤ := n - c_m m - Hstar
    have hu_bounds : (d : ℤ) * (Q : ℤ) ≤ u ∧ u ≤ (S : ℤ) - (Q : ℤ) := by
      dsimp only [u, bstar, c_m] at hn_lo hn_hi ⊢
      rw [hG_int] at hn_lo hn_hi ⊢
      exact ⟨by linarith, by linarith⟩
    have hu_abs : |(u : ℝ)| ≤ (S : ℝ) := by
      have hu0 : (0 : ℤ) ≤ u := le_trans (by positivity) hu_bounds.1
      have huS : u ≤ (S : ℤ) := le_trans hu_bounds.2 (by omega)
      rw [abs_of_nonneg (by exact_mod_cast hu0)]
      exact_mod_cast huS
    obtain ⟨cm_val, hcm_sing, r_v, hr_v, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hcm_sing]
    obtain ⟨hrv0, hrvQ⟩ := Finset.mem_Ico.mp (hRV_sub hr_v)
    have hrv_abs : |(r_v : ℝ)| ≤ (Q : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hrv0)]
      exact_mod_cast hrvQ.le
    refine int_mem_Icc_margin_of_abs_le hQ1 ?_
    have hid : (((c_m m + r_v : ℤ)) : ℝ) - cC =
        (((n : ℝ) - blockOmega * L) - ((Hstar : ℝ) - ∑ i : Fin (h - 1), cO i)) +
          (-(u : ℝ) + (r_v : ℝ)) := by
      have hn_eq : (n : ℝ) = (c_m m : ℝ) + (Hstar : ℝ) + (u : ℝ) := by
        dsimp only [u]; push_cast; ring
      push_cast
      linarith [hcC_add_cO]
    rw [hid]
    have h1 := (abs_sub ((n : ℝ) - blockOmega * L) ((Hstar : ℝ) - ∑ i : Fin (h - 1), cO i)).trans
      (add_le_add hn_abs hHstar_abs)
    have h2 : |-(u : ℝ) + (r_v : ℝ)| ≤ (S : ℝ) + (Q : ℝ) := by
      have := abs_add_le (-(u : ℝ)) (r_v : ℝ)
      rw [abs_neg] at this
      exact this.trans (add_le_add hu_abs hrv_abs)
    have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hp_cast : ((h - 1 : ℕ) : ℝ) * (Q : ℝ) + (Q : ℝ) = (h : ℝ) * (Q : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]; ring
    linarith [mul_pos hρ_pos (by linarith : 0 < L), mul_pos hε_pos (by linarith : 0 < L)]
  let ℱ_fin : ℤ → Finset ℤ := fun m ↦ Vtilde_m m + ∑ i : Fin (h - 1), Utilde i
  let 𝒯 : Set ℤ := {n : ℤ | n ≡ t [ZMOD (q j : ℤ)]}
  have hℱ_props : ∀ m ∈ ℳ,
      ((Finset.Icc (bstar + m * (G : ℤ)) (bstar + (m + 1) * (G : ℤ)) : Set ℤ) ∩ 𝒯 ⊆
        (ℱ_fin m : Set ℤ)) ∧
      ((ℱ_fin m : Set ℤ) ⊆ Set.Icc (bstar + m * (G : ℤ) - (d : ℤ) * (Q : ℤ))
        (bstar + (m + 1) * (G : ℤ) + (d : ℤ) * (Q : ℤ))) := by
    intro m _
    refine ⟨?_, ?_⟩
    · rintro n ⟨hn_Im, hn_mod⟩
      simp only [Finset.mem_coe, Finset.mem_Icc] at hn_Im
      change n ≡ t [ZMOD (q j : ℤ)] at hn_mod
      let u : ℤ := n - c_m m - Hstar
      have hu_Icc : u ∈ Finset.Icc ((d : ℤ) * (Q : ℤ)) ((S : ℤ) - (Q : ℤ)) := by
        dsimp only [u, bstar, c_m] at hn_Im ⊢
        rw [hG_int] at hn_Im ⊢
        exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      have hdvd_qj_Q : (q j : ℤ) ∣ (Q : ℤ) :=
        Int.ofNat_dvd.mpr (dvd_primeProd q (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
      have hdvd_shift : (q j : ℤ) ∣ m * (G : ℤ) + Hstar :=
        dvd_add (dvd_mul_of_dvd_right (dvd_trans hdvd_qj_Q hQ_dvd_G) m)
          (dvd_trans hdvd_qj_Q hQ_dvd_Hstar)
      have hshift_zero : m * (G : ℤ) + Hstar ≡ 0 [ZMOD (q j : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr hdvd_shift
      have hu_mod : u ≡ t - cstar [ZMOD (q j : ℤ)] := by
        have heq_u : u = (n - cstar) - (m * (G : ℤ) + Hstar) := by dsimp only [u, c_m]; ring
        rw [heq_u]
        simpa only [sub_zero] using (hn_mod.sub_right cstar).sub hshift_zero
      have hu_in := hbase_cov u hu_Icc hu_mod
      obtain ⟨r_v, hr_v, w, hw, hu_eq⟩ := Finset.mem_add.mp hu_in
      have hHw_in : Hstar + w ∈ ∑ i : Fin (h - 1), Utilde i :=
        add_mem_sum_fin_singleton_shift H E hw
      have hn_eq : n = (c_m m + r_v) + (Hstar + w) := by
        have : u = n - c_m m - Hstar := rfl
        linarith
      rw [Finset.mem_coe, hn_eq]
      exact Finset.add_mem_add
        (Finset.add_mem_add (Finset.mem_singleton_self _) hr_v) hHw_in
    · intro y hy
      rw [Finset.mem_coe] at hy
      obtain ⟨v_val, hv_val, u_val, hu_val, rfl⟩ := Finset.mem_add.mp hy
      obtain ⟨cm_val, hcm_sing, r_v, hr_v, rfl⟩ := Finset.mem_add.mp hv_val
      rw [Finset.mem_singleton.mp hcm_sing]
      have hu_sub : u_val - Hstar ∈ ∑ i : Fin (h - 1), E i :=
        mem_sum_fin_add_singleton_shift H E hu_val
      have hsum_in : r_v + (u_val - Hstar) ∈ R_V + ∑ i : Fin (h - 1), E i :=
        Finset.add_mem_add hr_v hu_sub
      obtain ⟨hlo_s, hhi_s⟩ := Finset.mem_Icc.mp (hbase_sub hsum_in)
      dsimp only [bstar, c_m]
      rw [hG_int]
      exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hℳ_card, m₀, _, hJ₀_sub_K, _, hJ₁_gen⟩ :=
    lem29 hQ1 hG1 hd1 bstar hK_ne huJ_le_uK hvK_le_vJ hK_len hℱ_props
  let A : ℤ := bstar + m₀ * (G : ℤ)
  let Vtilde : Finset ℤ := (ℳ.erase m₀).biUnion Vtilde_m
  let u_vec : Fin h → ℤ := fun ν ↦
    if h0 : ν.val = 0 then ⌈cC - ρ * L⌉ else ⌈cO ⟨ν.val - 1, by omega⟩ - ρ * L⌉
  let v_vec : Fin h → ℤ := fun ν ↦
    if h0 : ν.val = 0 then ⌊cC + ρ * L⌋ else ⌊cO ⟨ν.val - 1, by omega⟩ + ρ * L⌋
  let Ftilde : Fin h → Finset ℤ := fun ν ↦
    if h0 : ν.val = 0 then Vtilde else Utilde ⟨ν.val - 1, by omega⟩
  have hFtilde_sub : ∀ ν : Fin h,
      Ftilde ν ⊆ Finset.Icc (u_vec ν + ((h : ℤ) + 2) * (Q : ℤ))
        (v_vec ν - ((h : ℤ) + 2) * (Q : ℤ)) := by
    intro ν
    by_cases h0 : ν.val = 0
    · simp only [Ftilde, u_vec, v_vec, h0, ↓reduceDIte]
      exact Finset.biUnion_subset.mpr fun m hm ↦
        hVtilde_m_margin m (Finset.mem_of_mem_erase hm)
    · simp only [Ftilde, u_vec, v_vec, h0, ↓reduceDIte]
      exact hUtilde_margin ⟨ν.val - 1, by omega⟩
  have hFtilde_mod_av : ∀ ν : Fin h, ∀ x ∈ Ftilde ν,
      x ≡ f [ZMOD (q j : ℤ)] ∧ ∀ μ ∈ Finset.Icc 1 k, ¬ (x ≡ (e μ : ℤ) [ZMOD (q μ : ℤ)]) := by
    intro ν x hx
    by_cases h0 : ν.val = 0
    · simp only [Ftilde, h0, ↓reduceDIte] at hx
      obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨cm_val, hcm_sing, r_v, hr_v, rfl⟩ := Finset.mem_add.mp hxm
      rw [Finset.mem_singleton.mp hcm_sing]
      have hmod_Q : c_m m + r_v ≡ cstar + r_v [ZMOD (Q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hdiff : (cstar + r_v) - (c_m m + r_v) = -(m * (G : ℤ)) := by dsimp only [c_m]; ring
        rw [hdiff]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right hQ_dvd_G m)
      exact mod_primeProd_transfer hj hmod_Q (hRV_mod r_v hr_v).1 (hRV_mod r_v hr_v).2
    · simp only [Ftilde, h0, ↓reduceDIte] at hx
      let i : Fin (h - 1) := ⟨ν.val - 1, by omega⟩
      change x ∈ Utilde i at hx
      obtain ⟨hi_val, hhi_sing, e_i, he_i, rfl⟩ := Finset.mem_add.mp hx
      rw [Finset.mem_singleton.mp hhi_sing]
      have hmod_Q : H i + e_i ≡ e_i [ZMOD (Q : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hdiff : e_i - (H i + e_i) = -(H i) := by ring
        rw [hdiff]
        exact dvd_neg.mpr (dvd_mul_right (Q : ℤ) _)
      exact mod_primeProd_transfer hj hmod_Q (hE_mod i e_i he_i).1 (hE_mod i e_i he_i).2
  obtain ⟨Fstar, hFstar_sub, hFstar_sum_sub, hFstar_card, hFstar_av, hFstar_prox⟩ :=
    lem28_ii (L := L) hh le_rfl hk1 hkN hq u_vec v_vec Ftilde hFtilde_sub
      (fun ν x hx ↦ (hFtilde_mod_av ν x hx).2)
  let V : Finset ℤ := Fstar ⟨0, by omega⟩
  let U : Fin (h - 1) → Finset ℤ := fun i ↦ Fstar ⟨i.val + 1, by omega⟩
  have hFtilde_sum_eq : ∑ ν : Fin h, Ftilde ν = Vtilde + ∑ i : Fin (h - 1), Utilde i := by
    rw [sum_fin_split_head hh Ftilde]
    have h0 : Ftilde ⟨0, by omega⟩ = Vtilde := by simp [Ftilde]
    have h1 : ∀ i : Fin (h - 1), Ftilde ⟨i.val + 1, by omega⟩ = Utilde i := fun i ↦ by
      simp [Ftilde]
    rw [h0, Finset.sum_congr rfl fun i _ ↦ h1 i]
  have hFstar_sum_eq : ∑ ν : Fin h, Fstar ν = V + ∑ i : Fin (h - 1), U i :=
    sum_fin_split_head hh Fstar
  let ℱ_set : Set ℤ := ⋃ m ∈ (ℳ.erase m₀ : Set ℤ), (ℱ_fin m : Set ℤ)
  have hℱ_eq_Ftilde : ℱ_set = ((∑ ν : Fin h, Ftilde ν : Finset ℤ) : Set ℤ) := by
    rw [hFtilde_sum_eq]
    dsimp only [Vtilde]
    rw [biUnion_add_distrib, Finset.coe_biUnion]
  let ℋ_fin : Finset ℤ := V + ∑ i : Fin (h - 1), U i
  have hℱ_sub_ℋ : ℱ_set ⊆ (ℋ_fin : Set ℤ) := by
    dsimp only [ℋ_fin]
    rw [hℱ_eq_Ftilde, ← hFstar_sum_eq]
    exact Finset.coe_subset.mpr hFstar_sum_sub
  have hℋ_sub_thick : (ℋ_fin : Set ℤ) ⊆ ℱ_set + Set.Icc (-(Δ : ℤ)) (Δ : ℤ) := by
    intro y hy
    dsimp only [ℋ_fin] at hy
    rw [Finset.mem_coe, ← hFstar_sum_eq] at hy
    obtain ⟨y₀, hy₀, hdist⟩ := hFstar_prox y hy
    have hy₀_ℱ : y₀ ∈ ℱ_set := by rw [hℱ_eq_Ftilde]; exact Finset.mem_coe.mpr hy₀
    have hΔ_cast : (h : ℤ) * ((h : ℤ) + 1) * (Q : ℤ) = (Δ : ℤ) := by dsimp only [Δ]; push_cast; ring
    rw [hΔ_cast] at hdist
    refine ⟨y₀, hy₀_ℱ, y - y₀, Set.mem_Icc.mpr (abs_le.mp hdist), by ring⟩
  obtain ⟨⟨hJ₁_sub_J₀_raw, _⟩, hcov_J, hdisj_set, hcards_fn⟩ :=
    hJ₁_gen Δ (ℋ_fin : Set ℤ) hℱ_sub_ℋ hℋ_sub_thick
  obtain ⟨hcard_J₀, hcard_J₁⟩ := hcards_fn h2d1_lt_G
  let uJ₀ : ℤ := A
  let vJ₀ : ℤ := A + (G : ℤ)
  let uJ₁ : ℤ := A + ((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ)
  let vJ₁ : ℤ := A + (G : ℤ) - ((d : ℤ) + 1) * (Q : ℤ) - (Δ : ℤ)
  have hIblock_eq : Finset.Icc (bstar + m₀ * (G : ℤ)) (bstar + (m₀ + 1) * (G : ℤ)) =
      Finset.Icc uJ₀ vJ₀ := by
    dsimp only [uJ₀, vJ₀, A]; congr 1; ring
  dsimp only at hJ₀_sub_K hJ₁_sub_J₀_raw hcov_J hcard_J₀
  rw [hIblock_eq] at hJ₀_sub_K hJ₁_sub_J₀_raw hcov_J hcard_J₀
  rw [← hwinK_eq] at hJ₀_sub_K
  rw [← hwinJ_eq] at hcov_J
  have h2d1_int : 2 * (((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ)) < (G : ℤ) := by
    have hc : ((2 * (d + 1) * Q + 2 * Δ : ℕ) : ℤ) < (G : ℤ) := Int.ofNat_lt.mpr h2d1_lt_G
    push_cast at hc; linarith
  have hshift_pos : 0 < ((d : ℤ) + 1) * (Q : ℤ) + (Δ : ℤ) := by positivity
  have huJ₀_le_uJ₁ : uJ₀ ≤ uJ₁ := by dsimp only [uJ₀, uJ₁]; linarith
  have huJ₁_le_vJ₁ : uJ₁ ≤ vJ₁ := by dsimp only [uJ₁, vJ₁]; linarith
  have hvJ₁_le_vJ₀ : vJ₁ ≤ vJ₀ := by dsimp only [vJ₁, vJ₀]; linarith
  have hJ₁_card_eq : #(Finset.Icc uJ₁ vJ₁) = S - D_h * Q + 1 := by
    change #(Finset.Icc uJ₁ vJ₁) = G - 2 * (d + 1) * Q - 2 * Δ + 1 at hcard_J₁
    rw [hcard_J₁, hG_def]
    have hsum_Dh : (d + 1) * Q + 2 * (d + 1) * Q + 2 * Δ = D_h * Q := by
      dsimp only [Δ, D_h]; ring
    omega
  have hV_sub_C : V ⊆ blockIntInterval h b ρ L (blockC h b) := by
    rw [blockIntInterval_def, intInterval_def]
    simpa only [u_vec, v_vec, ↓reduceDIte, cC] using hFstar_sub ⟨0, by omega⟩
  have hU_sub_O : ∀ i : Fin (h - 1), U i ⊆ blockIntInterval h b ρ L (blockO h b i.val) := by
    intro i
    rw [blockIntInterval_def, intInterval_def]
    have hsub := hFstar_sub ⟨i.val + 1, by omega⟩
    simpa only [u_vec, v_vec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, cO] using hsub
  have hV_mod_av : ∀ x ∈ V, AvoidsPrefixResidues N k e q L x ∧ x ≡ f [ZMOD (q j : ℤ)] := by
    intro x hx
    obtain ⟨⟨z, hz, hxz⟩, hav⟩ := hFstar_av ⟨0, by omega⟩ x hx
    exact ⟨hav, (mod_primeProd_transfer hj hxz (hFtilde_mod_av _ z hz).1
      (hFtilde_mod_av _ z hz).2).1⟩
  have hU_mod_av : ∀ i : Fin (h - 1), ∀ x ∈ U i,
      AvoidsPrefixResidues N k e q L x ∧ x ≡ f [ZMOD (q j : ℤ)] := by
    intro i x hx
    obtain ⟨⟨z, hz, hxz⟩, hav⟩ := hFstar_av ⟨i.val + 1, by omega⟩ x hx
    exact ⟨hav, (mod_primeProd_transfer hj hxz (hFtilde_mod_av _ z hz).1
      (hFtilde_mod_av _ z hz).2).1⟩
  have hℳ_bound : (#ℳ : ℝ) ≤ C_M * (L / (T : ℝ)) := by
    have hG_lb : (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ (G : ℝ) := by
      have hd1_Dh : d + 1 ≤ D_h := by dsimp only [D_h]; omega
      have hle_nat : S - D_h * Q ≤ G := by
        rw [hG_def]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right Q hd1_Dh) S
      exact hsub_lb.trans (by exact_mod_cast hle_nat)
    have hℳ_ub : (#ℳ : ℝ) ≤ 2 + (#(windowJ ρ L) : ℝ) / (G : ℝ) := by rwa [hwinJ_eq]
    exact lem35_active_card_bound hρ_pos hζ_pos hL1 hT_pos hTL_one hG1 hG_lb hℳ_ub
  have hV_card_gen : (#V : ℝ) ≤ ((2 * h + 3 : ℕ) : ℝ) * (#ℳ : ℝ) * (#R_V : ℝ) := by
    have hc0 : #V ≤ (2 * h + 3) * #Vtilde := by
      simpa only [Ftilde, ↓reduceDIte] using hFstar_card ⟨0, by omega⟩
    have hc1 : #Vtilde ≤ #(ℳ.erase m₀) * #R_V := by
      calc
        #Vtilde ≤ ∑ m ∈ ℳ.erase m₀, #(Vtilde_m m) := Finset.card_biUnion_le
        _ = ∑ _m ∈ ℳ.erase m₀, #R_V :=
          Finset.sum_congr rfl fun m _ ↦ singleton_translate_card (c_m m) R_V
        _ = #(ℳ.erase m₀) * #R_V := by simp
    have hc2 : #(ℳ.erase m₀) ≤ #ℳ := Finset.card_le_card (Finset.erase_subset m₀ ℳ)
    have hnat : #V ≤ (2 * h + 3) * (#ℳ * #R_V) :=
      hc0.trans (Nat.mul_le_mul_left _ (hc1.trans (Nat.mul_le_mul_right _ hc2)))
    have hcast : (#V : ℝ) ≤ (((2 * h + 3) * (#ℳ * #R_V) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, mul_assoc] using hcast
  have hU_card_gen : ∀ i : Fin (h - 1), (#(U i) : ℝ) ≤ ((2 * h + 3 : ℕ) : ℝ) * (#(E i) : ℝ) := by
    intro i
    have hc0 : #(U i) ≤ (2 * h + 3) * #(Utilde i) := by
      have h := hFstar_card ⟨i.val + 1, by omega⟩
      simpa only [Ftilde, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] using h
    rw [singleton_translate_card (H i) (E i)] at hc0
    exact_mod_cast hc0
  refine ⟨uJ₀, vJ₀, uJ₁, vJ₁, V, U,
    ⟨huJ₀_le_uJ₁, huJ₁_le_vJ₁, hvJ₁_le_vJ₀, hJ₁_sub_J₀_raw, hJ₀_sub_K⟩,
    ⟨hV_sub_C, hU_sub_O⟩, ?_, ?_, ?_,
    ⟨fun x hx ↦ (hV_mod_av x hx).1, fun i x hx ↦ (hU_mod_av i x hx).1⟩,
    ⟨fun x hx ↦ (hV_mod_av x hx).2, fun i x hx ↦ (hU_mod_av i x hx).2⟩, ?_, ?_⟩
  · refine ⟨?_, by exact_mod_cast Finset.card_le_card hJ₁_sub_J₀_raw, ?_, ?_⟩
    · rw [hJ₁_card_eq, Nat.cast_add, Nat.cast_one]
      linarith [hsub_lb]
    · rw [hcard_J₀, Nat.cast_add, Nat.cast_one]
      have hGS : (G : ℝ) ≤ (S : ℝ) := by exact_mod_cast hG_le_S
      linarith [hS_ub]
    · intro hh2_eq
      rw [hJ₁_card_eq, Nat.cast_add, Nat.cast_one]
      linarith [hsub_lb2 hh2_eq]
  · intro n hn_diff hn_mod
    exact hcov_J ⟨Finset.mem_coe.mpr hn_diff, hn_mod⟩
  · exact Finset.disjoint_coe.mp hdisj_set
  · intro hh3
    obtain ⟨hRV1, hEi_bd⟩ := hcard_ge3 hh3
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_sum]
      calc
        ∑ i : Fin (h - 1), (#(U i) : ℝ)
            ≤ ∑ i : Fin (h - 1),
                ((2 * h + 3 : ℕ) : ℝ) *
                  (Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ (hU_card_gen i).trans
            (mul_le_mul_of_nonneg_left (hEi_bd i) (Nat.cast_nonneg _))
        _ = ((h - 1 : ℕ) : ℝ) * ((2 * h + 3 : ℕ) : ℝ) * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) *
              (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) := by
          simp [Finset.sum_const]; ring
        _ ≤ ((h : ℝ) * ((2 * h + 3 : ℕ) : ℝ) * Real.exp ((2 : ℝ) ^ (-10 : ℝ))) *
              (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) := by
          have hp_le_h : ((h - 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.sub_le h 1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hp_le_h (Nat.cast_nonneg _)) (by positivity))
            (by positivity)
    · rw [hRV1, Nat.cast_one, mul_one] at hV_card_gen
      rw [mul_assoc]
      exact hV_card_gen.trans (mul_le_mul_of_nonneg_left hℳ_bound (Nat.cast_nonneg _))
  · intro hh2_eq
    obtain ⟨hRV_pow, hEi_bd⟩ := hcard_eq2 hh2_eq
    have h2h3 : ((2 * h + 3 : ℕ) : ℝ) = 7 := by subst hh2_eq; norm_num
    refine ⟨fun i ↦ ?_, ?_⟩
    · calc
        (#(U i) : ℝ) ≤ 7 * (#(E i) : ℝ) := by rw [← h2h3]; exact hU_card_gen i
        _ ≤ 7 * (ζ * ((T : ℝ) / (q j : ℝ))) := mul_le_mul_of_nonneg_left (hEi_bd i) (by norm_num)
        _ = (7 * ζ) * ((T : ℝ) / (q j : ℝ)) := by ring
    · have hRV_le : (#R_V : ℝ) ≤ (2 : ℝ) ^ k := by
        rw [hRV_pow, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      calc
        (#V : ℝ) ≤ 7 * (#ℳ : ℝ) * (#R_V : ℝ) := by rw [← h2h3]; exact hV_card_gen
        _ ≤ 7 * (C_M * (L / (T : ℝ))) * (2 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hℳ_bound (by norm_num)) hRV_le
            (Nat.cast_nonneg _) (by positivity)
        _ = (7 * C_M) * ((2 : ℝ) ^ k * L / (T : ℝ)) := by ring

/-! ### 4. Uniform Subpolynomial Factor Bound and Main Window Decomposition -/

private lemma two_pow_k_mul_L_div_T_le {N k T : ℕ} {θ σ η q₀ Cstar L : ℝ} {q : ℕ → ℕ}
    (hθ_lo : 1 / 2 < θ) (hσ_pos : 0 < σ) (hη_σ : η ≤ 1 / (2 * σ))
    (hL1 : 1 ≤ L) (hTL_lo : (σ / 2) * L ^ θ ≤ (T : ℝ)) (hTL_hi : (T : ℝ) ≤ σ * L)
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hq : PrimeGrowthSeq 2 q₀ Cstar N q)
    (hQT : (primeProd q k : ℝ) ≤ η * (T : ℝ)) :
    (2 : ℝ) ^ k * L / (T : ℝ) ≤
      (2 * Real.exp (Real.log 2 / (4 * (θ - 1 / 2))) / σ) * L ^ θ := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
  let δ' : ℝ := θ - 1 / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hQ_le_L : (primeProd q k : ℝ) ≤ L := by
    have hηT : η * (T : ℝ) ≤ (1 / (2 * σ)) * (σ * L) := by
      have hη_nn : 0 ≤ η := by
        by_contra hneg
        have : η * (T : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hneg)
          (Nat.cast_nonneg T)
        have hQ_pos : (0 : ℝ) < (primeProd q k : ℝ) := by
          exact_mod_cast primeProd_pos fun ν hν ↦
            ((primeGrowthSeq_iff.mp hq).1 ν (Finset.Icc_subset_Icc_right hkN hν)).pos
        linarith
      exact mul_le_mul hη_σ hTL_hi (Nat.cast_nonneg T) (by positivity)
    have hrhs : (1 / (2 * σ)) * (σ * L) = L / 2 := by field_simp
    linarith [hQT.trans hηT]
  have hk_up := lem21_k_upper (by decide : 2 ≤ 2) hq hk1 hkN hQ_le_L
  have hsqrt_simp : 2 * Real.log L / (((2 : ℕ) : ℝ) * Real.log 2) = Real.log L / Real.log 2 := by
    push_cast
    field_simp
  rw [hsqrt_simp, Real.sqrt_div hlogL_nn] at hk_up
  have hk_log : (k : ℝ) * Real.log 2 ≤ Real.sqrt (Real.log L) * Real.sqrt (Real.log 2) := by
    have hsqrt2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
    have hk_mul := (le_div_iff₀ hsqrt2_pos).mp hk_up
    calc
      (k : ℝ) * Real.log 2 = ((k : ℝ) * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2) := by
        rw [mul_assoc, Real.mul_self_sqrt hlog2_pos.le]
      _ ≤ Real.sqrt (Real.log L) * Real.sqrt (Real.log 2) :=
        mul_le_mul_of_nonneg_right hk_mul hsqrt2_pos.le
  have hamgm : Real.sqrt (Real.log L) * Real.sqrt (Real.log 2) ≤
      δ' * Real.log L + Real.log 2 / (4 * δ') := by
    have hsδ_pos : 0 < Real.sqrt δ' := Real.sqrt_pos.mpr hδ'_pos
    have hsq_nn : 0 ≤ (Real.sqrt δ' * Real.sqrt (Real.log L) -
        Real.sqrt (Real.log 2) / (2 * Real.sqrt δ')) ^ 2 := sq_nonneg _
    have hexpand : (Real.sqrt δ' * Real.sqrt (Real.log L) -
        Real.sqrt (Real.log 2) / (2 * Real.sqrt δ')) ^ 2 =
        (Real.sqrt δ') ^ 2 * (Real.sqrt (Real.log L)) ^ 2 -
          Real.sqrt (Real.log L) * Real.sqrt (Real.log 2) +
          (Real.sqrt (Real.log 2)) ^ 2 / (4 * (Real.sqrt δ') ^ 2) := by
      field_simp
      ring
    rw [hexpand, Real.sq_sqrt hδ'_pos.le, Real.sq_sqrt hlogL_nn, Real.sq_sqrt hlog2_pos.le]
      at hsq_nn
    linarith
  have h2k_le : (2 : ℝ) ^ k ≤ Real.exp (Real.log 2 / (4 * δ')) * L ^ δ' := by
    have h2k_eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast 2 k, Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hexp_le := Real.exp_le_exp.mpr (hk_log.trans hamgm)
    rw [add_comm, Real.exp_add, mul_comm δ' (Real.log L), ← Real.rpow_def_of_pos hL_pos]
      at hexp_le
    rwa [h2k_eq]
  have hT_pos : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hTL_lo
  have hrpow_le : L ^ δ' * L / L ^ θ ≤ L ^ θ := by
    have hcomb : L ^ δ' * L / L ^ θ = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hL_pos.ne', ← Real.rpow_sub hL_pos]
      congr 1; dsimp only [δ']; ring
    rw [hcomb]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hθ_lo.le
  calc
    (2 : ℝ) ^ k * L / (T : ℝ)
        ≤ (Real.exp (Real.log 2 / (4 * δ')) * L ^ δ' * L) / (T : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2k_le hL_pos.le) hT_pos.le
    _ ≤ (Real.exp (Real.log 2 / (4 * δ')) * L ^ δ' * L) / ((σ / 2) * L ^ θ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hTL_lo
    _ = (2 * Real.exp (Real.log 2 / (4 * δ')) / σ) * (L ^ δ' * L / L ^ θ) := by field_simp
    _ ≤ (2 * Real.exp (Real.log 2 / (4 * δ')) / σ) * L ^ θ :=
      mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- Uniform target-window decomposition and isolated subinterval construction:
for `h ≥ 2`, `1 / h < θ ≤ 1 / (h - 1)`, and fixed parameters `(b, ρ, R, σ, ζ, η, q₀, Cstar)`
satisfying `FixedParamBounds`, there exist a threshold `L₀ > 0` and constants
`c_J, C_J, C_U, C_V > 0` (depending only on `h, θ` and the fixed parameters) such that for every
`L ≥ L₀`, `T = ⌊σ L^{(h - 1) θ}⌋₊`, admissible sequence `(e, q)` with `k = maxProdIndex N q (η T)`
and `j ∈ [1, k]`, and congruences `r ≡ e_j + h B_0 (mod q_j)` and `t ≡ e_j + (h - 1) r (mod q_j)`,
there exist nested closed integer intervals `J₁ = [uJ₁, vJ₁] ⊆ J₀ = [uJ₀, vJ₀] ⊆ windowK ρ L` and
finite sets `V ⊆ B_C(L)` and `U_i ⊆ B_{O_i}(L)` covering `(windowJ ρ L \ J₀) ∩ (t + q_j ℤ)` while
keeping `J₁` disjoint from `V + ∑ i, U_i`, ensuring `AvoidsPrefixResidues` and congruence to
`e_j + (h - 1) B_0 (mod q_j)` on `V` and each `U_i`, and satisfying all cardinality bounds for
`J₀, J₁, U_i, V` in both regimes `h ≥ 3` and `h = 2`. -/
theorem lem35 {h b : ℕ} {θ ρ R σ ζ η q₀ Cstar : ℝ}
    (hh : 2 ≤ h) (hθ_lo : 1 / (h : ℝ) < θ) (hθ_hi : θ ≤ 1 / ((h - 1 : ℕ) : ℝ))
    (hbounds : FixedParamBounds h b ρ R σ ζ η q₀ Cstar) :
    ∃ L₀ > (0 : ℝ), ∃ c_J > (0 : ℝ), ∃ C_J > (0 : ℝ), ∃ C_U > (0 : ℝ), ∃ C_V > (0 : ℝ),
      ∀ L : ℝ, L₀ ≤ L →
        let T : ℕ := ⌊σ * L ^ (((h - 1 : ℕ) : ℝ) * θ)⌋₊
        ∀ (N j : ℕ) (e q : ℕ → ℕ) (A₀ : Finset ℕ),
          1 ≤ N → (∀ a ∈ A₀, (a : ℝ) ≤ L / R) → (primeProd q 1 : ℝ) ≤ η * (T : ℝ) →
          PrimeGrowthSeq h q₀ Cstar N q → PairwiseResidueIsolated N e q A₀ →
          let k : ℕ := maxProdIndex N q (η * (T : ℝ))
          j ∈ Finset.Icc 1 k → (e j : ℝ) ≤ ρ * (T : ℝ) / 10 →
          ((q j ^ (h - 1) : ℕ) : ℝ) ≤ L ^ ((h : ℝ) * θ - 1) →
          ∀ (r t : ℤ), r ≡ (e j : ℤ) + (h : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)] →
          t ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * r [ZMOD (q j : ℤ)] →
          ∃ (uJ₀ vJ₀ uJ₁ vJ₁ : ℤ) (V : Finset ℤ) (U : Fin (h - 1) → Finset ℤ),
            let J₀ : Finset ℤ := Finset.Icc uJ₀ vJ₀
            let J₁ : Finset ℤ := Finset.Icc uJ₁ vJ₁
            (uJ₀ ≤ uJ₁ ∧ uJ₁ ≤ vJ₁ ∧ vJ₁ ≤ vJ₀ ∧ J₁ ⊆ J₀ ∧ J₀ ⊆ windowK ρ L) ∧
            (V ⊆ blockIntInterval h b ρ L (blockC h b) ∧
              ∀ i : Fin (h - 1), U i ⊆ blockIntInterval h b ρ L (blockO h b i.val)) ∧
            (c_J * (T : ℝ) ≤ (#J₀ : ℝ) ∧ (#J₀ : ℝ) ≤ C_J * (T : ℝ) ∧
              c_J * (T : ℝ) ≤ (#J₁ : ℝ) ∧ (#J₁ : ℝ) ≤ C_J * (T : ℝ)) ∧
            (∀ n ∈ windowJ ρ L \ J₀, n ≡ t [ZMOD (q j : ℤ)] →
              n ∈ V + ∑ i : Fin (h - 1), U i) ∧
            Disjoint J₁ (V + ∑ i : Fin (h - 1), U i) ∧
            ((∀ x ∈ V, AvoidsPrefixResidues N k e q L x) ∧
              ∀ i : Fin (h - 1), ∀ x ∈ U i, AvoidsPrefixResidues N k e q L x) ∧
            ((∀ x ∈ V, x ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)]) ∧
              ∀ i : Fin (h - 1), ∀ x ∈ U i,
                x ≡ (e j : ℤ) + ((h - 1 : ℕ) : ℤ) * (shiftBase h : ℤ) [ZMOD (q j : ℤ)]) ∧
            (3 ≤ h → ((∑ i : Fin (h - 1), #(U i) : ℕ) : ℝ) ≤
                C_U * (T : ℝ) ^ (1 / ((h - 1 : ℕ) : ℝ)) ∧
              (#V : ℝ) ≤ C_V * (L / (T : ℝ))) ∧
            (h = 2 → (∀ i : Fin (h - 1), (#(U i) : ℝ) ≤ C_U * ((T : ℝ) / (q j : ℝ))) ∧
              (#V : ℝ) ≤ C_V * ((2 : ℝ) ^ k * L / (T : ℝ)) ∧ (#V : ℝ) ≤ C_V * L ^ θ) ∧
            (#J₀ : ℝ) ≤ ζ * (T : ℝ) + 1 ∧
            ((3 ≤ h → (ζ / (2 : ℝ) ^ h) * (T : ℝ) ≤ (#J₁ : ℝ)) ∧
              (h = 2 → (ζ / 2) * (T : ℝ) ≤ (#J₁ : ℝ))) := by
  have hfp := fixedParamBounds_iff.mp hbounds
  have hρ_pos : 0 < ρ := hfp.2.1
  have hσ_pos : 0 < σ := hfp.2.2.2.2.1
  have hζ_pos : 0 < ζ := hfp.2.2.2.2.2.2.1
  have hη_σ : η ≤ 1 / (2 * σ) :=
    (le_min_iff.mp (le_min_iff.mp hfp.2.2.2.2.2.2.2.2.2.1).1).1
  have hε_pos : 0 < paramEps ρ := by rw [paramEps_def]; positivity
  let κ : ℝ := ((h - 1 : ℕ) : ℝ) * θ
  have hp_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hκ_pos : 0 < κ := mul_pos hp_pos (lt_trans (by positivity) hθ_lo)
  have hκ_le1 : κ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hθ_hi hp_pos.le
    rwa [mul_one_div_cancel hp_pos.ne'] at hm
  let M_req : ℝ := max 2 (2 * ((2 : ℝ) ^ h / ζ))
  have hM_req_pos : 0 < M_req := lt_max_of_lt_left (by norm_num)
  let L₀ : ℝ := max (max 1 (8 / paramEps ρ + 1)) ((M_req / σ) ^ (1 / κ))
  let c_J : ℝ := ζ / (2 : ℝ) ^ h
  let C_J : ℝ := ζ + 1
  let C_U : ℝ := (h : ℝ) * ((2 * h + 3 : ℕ) : ℝ) * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) + 7 * ζ
  let C_M : ℝ := 2 + (2 * paramEps ρ + 1) * (2 : ℝ) ^ h / ζ
  let C_2 : ℝ := if h = 2 then 2 * Real.exp (Real.log 2 / (4 * (θ - 1 / 2))) / σ else 1
  have hC_M_pos : 0 < C_M := by dsimp only [C_M]; positivity
  have hC_2_pos : 0 < C_2 := by
    dsimp only [C_2]; split_ifs <;> [positivity; norm_num]
  let C_V : ℝ := ((2 * h + 3 : ℕ) : ℝ) * C_M * max 1 C_2
  refine ⟨L₀, lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one),
    c_J, by positivity, C_J, by positivity, C_U, by positivity, C_V, by positivity, ?_⟩
  intro L hL T N j e q A₀ hN _ hQ1 hq _ k hj _ _ r t hr ht
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_win : 8 / paramEps ρ < L := by
    have hle : 8 / paramEps ρ + 1 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    linarith
  have hM_le_σL : M_req ≤ σ * L ^ κ := by
    have hpow_le : (M_req / σ) ^ (1 / κ) ≤ L := le_trans (le_max_right _ _) hL
    have hrpow := Real.rpow_le_rpow (by positivity) hpow_le hκ_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκ_pos.ne', Real.rpow_one] at hrpow
    exact (div_le_iff₀' hσ_pos).mp hrpow
  have h2_le_σL : 2 ≤ σ * L ^ κ := le_trans (le_max_left _ _) hM_le_σL
  have hT_lo : (σ / 2) * L ^ κ ≤ (T : ℝ) := by
    dsimp only [T]; linarith [Nat.lt_floor_add_one (σ * L ^ κ)]
  have hT_hi_κ : (T : ℝ) ≤ σ * L ^ κ := Nat.floor_le (by positivity)
  have hTL : (T : ℝ) ≤ σ * L := by
    have hLκ_le : L ^ κ ≤ L :=
      (Real.rpow_le_rpow_of_exponent_le hL1 hκ_le1).trans_eq (Real.rpow_one L)
    exact hT_hi_κ.trans (mul_le_mul_of_nonneg_left hLκ_le hσ_pos.le)
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by linarith
  have hT_large : 1 ≤ (ζ / (2 : ℝ) ^ h) * (T : ℝ) := by
    have h1 : 2 * ((2 : ℝ) ^ h / ζ) ≤ σ * L ^ κ := le_trans (le_max_right _ _) hM_le_σL
    have h1_half : (2 : ℝ) ^ h / ζ ≤ (σ / 2) * L ^ κ := by linarith
    have h2 : (2 : ℝ) ^ h / ζ ≤ (T : ℝ) := h1_half.trans hT_lo
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ζ / (2 : ℝ) ^ h)
    have hlhs : (ζ / (2 : ℝ) ^ h) * ((2 : ℝ) ^ h / ζ) = 1 := by field_simp
    rwa [hlhs] at hm
  obtain ⟨hk1, hkN, hQT, _, _⟩ := maxProdIndex_spec hN hQ1
  obtain ⟨uJ₀, vJ₀, uJ₁, vJ₁, V, U, hJ_inc, hVU_sub,
    ⟨hJ₁_lb, hJ₁_le_J₀, hJ₀_ub_zeta, hJ₁_lb2⟩, hcov, hdisj, havoid, hcong, hge3, heq2⟩ :=
    lem35_shifted_isolation hh hk1 hkN hj hbounds hq hL1 hTL hQT hT_large hL_win hr ht
  have hJ₀_ub_CJ : (#(Finset.Icc uJ₀ vJ₀) : ℝ) ≤ C_J * (T : ℝ) := by
    dsimp only [C_J]; linarith
  refine ⟨uJ₀, vJ₀, uJ₁, vJ₁, V, U, ?_⟩
  dsimp only
  refine ⟨hJ_inc, hVU_sub,
    ⟨hJ₁_lb.trans hJ₁_le_J₀, hJ₀_ub_CJ, hJ₁_lb, hJ₁_le_J₀.trans hJ₀_ub_CJ⟩,
    hcov, hdisj, havoid, hcong, ?_, ?_, hJ₀_ub_zeta, ⟨fun _ ↦ hJ₁_lb, hJ₁_lb2⟩⟩
  · intro hh3
    obtain ⟨hU_bd, hV_bd⟩ := hge3 hh3
    refine ⟨hU_bd.trans (mul_le_mul_of_nonneg_right (by dsimp [C_U]; linarith) (by positivity)),
      hV_bd.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    dsimp only [C_V]
    exact le_mul_of_one_le_right (by positivity) (le_max_left 1 C_2)
  · intro hh2_eq
    obtain ⟨hU_bd, hV_bd⟩ := heq2 hh2_eq
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · refine (hU_bd i).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      dsimp only [C_U]
      have : 0 ≤ (h : ℝ) * ((2 * h + 3 : ℕ) : ℝ) * Real.exp ((2 : ℝ) ^ (-10 : ℝ)) := by positivity
      linarith
    · have h7 : 7 * C_M ≤ C_V := by
        have h2h3 : ((2 * h + 3 : ℕ) : ℝ) = 7 := by subst hh2_eq; norm_num
        dsimp only [C_V]; rw [h2h3]
        exact le_mul_of_one_le_right (by positivity) (le_max_left 1 C_2)
      exact hV_bd.trans (mul_le_mul_of_nonneg_right h7 (by positivity))
    · subst hh2_eq
      have hθ_half : 1 / 2 < θ := by simpa using hθ_lo
      have hκ_eq : κ = θ := by dsimp only [κ]; norm_num
      rw [hκ_eq] at hT_lo
      have h2k_bd := two_pow_k_mul_L_div_T_le hθ_half hσ_pos hη_σ hL1 hT_lo hTL hk1 hkN hq hQT
      have hC2_eq : C_2 = 2 * Real.exp (Real.log 2 / (4 * (θ - 1 / 2))) / σ := by simp [C_2]
      rw [← hC2_eq] at h2k_bd
      have h7C2 : 7 * C_M * C_2 ≤ C_V := by
        dsimp only [C_V]
        have h7_cast : ((2 * 2 + 3 : ℕ) : ℝ) = 7 := by norm_num
        rw [h7_cast]
        exact mul_le_mul_of_nonneg_left (le_max_right 1 C_2) (by positivity)
      calc
        (#V : ℝ) ≤ (7 * C_M) * ((2 : ℝ) ^ k * L / (T : ℝ)) := hV_bd
        _ ≤ (7 * C_M) * (C_2 * L ^ θ) := mul_le_mul_of_nonneg_left h2k_bd (by positivity)
        _ = (7 * C_M * C_2) * L ^ θ := by ring
        _ ≤ C_V * L ^ θ := mul_le_mul_of_nonneg_right h7C2 (by positivity)

end Papers.arxiv_2609_38865
