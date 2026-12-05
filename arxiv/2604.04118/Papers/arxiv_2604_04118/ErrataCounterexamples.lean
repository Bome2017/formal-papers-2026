module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Three Mathematical Discrepancies in `arXiv:2604.04118`

Formal compiling counterexamples under standard Lean axioms for the three mathematical
discrepancies identified in `main.tex`:

1. `Papers.arxiv_2604_04118.counterexample_deletionMono_not_preserved`:
   In Definition  (Property 5) and `main.tex` line 197, coordinate deletion
   monotonicity of the local structural functions `f_{pa(i)}` is not preserved under recursive
   composition along a DAG; on the chain `0 → 1 → 2` (`V = Fin 3`), all local functions satisfy
   Properties 1–5 (`IsLocalStructuralFn`), yet `F_{An(2)}(2, 1, 1) = 3 + 81000 / 16384 <
   1 + 1000 / 128 = F_{An(2)}(0, 1, 1)`.
2. `Papers.arxiv_2604_04118.counterexample_lp_air_ne_linear`:
   In Section 3.2 Example 3 (`main.tex` lines 298 and 303–312), the AIR matrix of the `ℓ_p` model
   does not agree with the linear SCM formula for `p ≠ 1`; on the diamond DAG (`V = Fin 4`,
   edges `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) with unit weights and `p = 2`,
   `F_{0,3} = √2 ≠ 2`.
3. `Papers.arxiv_2604_04118.counterexample_alg_unpowered_update`:
   In Algorithm  (line 441) and Proposition  (lines 480–483),
   the update omits the `α`-th power; on `0 → 1` (`V = Fin 2`) with unit linear weights and
   `α = 2`, `F̃_{0,1} = 1 / √2` and `Γ*_{1,0} = ∑_{h ∈ An(0) ∩ An(1)} F̃_{h,1}^2 = 1 / 2`, so
   `Γ*_{1,0} - 0 = 1 / 2 ≠ 1 / √2`, whereas `(Γ*_{1,0} - 0)^(1 / 2) = 1 / √2`.
-/

public section

open Filter Relation Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Erratum 1: Coordinate Deletion Monotonicity Is Not Inherited Along a DAG -/

section Erratum1

private def chainGraph3 : Digraph (Fin 3) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩

private lemma chainGraph3_isAcyclic : chainGraph3.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [chainGraph3]

private lemma mem_An_chainGraph3_two (k : Fin 3) : k ∈ An chainGraph3 2 := by
  rw [mem_An_iff]
  fin_cases k
  · exact ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) (ReflTransGen.single (Or.inr ⟨rfl, rfl⟩))
  · exact ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
  · exact ReflTransGen.refl

private lemma not_mem_pa_chainGraph3_zero (u : Fin 3) : u ∉ pa chainGraph3 0 := by
  rw [mem_pa_iff]
  fin_cases u <;> simp [chainGraph3]

private lemma zero_mem_pa_chainGraph3_one : (0 : Fin 3) ∈ pa chainGraph3 1 := by
  rw [mem_pa_iff]
  simp [chainGraph3]

private lemma eq_zero_of_mem_pa_chainGraph3_one {u : Fin 3} (hu : u ∈ pa chainGraph3 1) :
    u = 0 := by
  rw [mem_pa_iff] at hu
  fin_cases u <;> simp_all [chainGraph3]

private lemma one_mem_pa_chainGraph3_two : (1 : Fin 3) ∈ pa chainGraph3 2 := by
  rw [mem_pa_iff]
  simp [chainGraph3]

private lemma eq_one_of_mem_pa_chainGraph3_two {u : Fin 3} (hu : u ∈ pa chainGraph3 2) :
    u = 1 := by
  rw [mem_pa_iff] at hu
  fin_cases u <;> simp_all [chainGraph3]

private noncomputable def erratum1Bump (p : ℝ≥0 × ℝ≥0) : ℝ≥0 :=
  if p.1 + p.2 = 0 then 0 else
    Real.toNNReal (1000 * (p.1 : ℝ) ^ 4 * (p.2 : ℝ) ^ 4 / ((p.1 : ℝ) + (p.2 : ℝ)) ^ 7)

private noncomputable def erratum1Kernel (a b : ℝ≥0) : ℝ≥0 :=
  max a b + erratum1Bump (a, b)

private lemma erratum1Kernel_vanish_iff (a b : ℝ≥0) :
    erratum1Kernel a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hmax : max a b = 0 := (add_eq_zero.mp h).1
    exact ⟨le_antisymm (le_trans (le_max_left a b) (le_of_eq hmax)) bot_le,
           le_antisymm (le_trans (le_max_right a b) (le_of_eq hmax)) bot_le⟩
  · rintro ⟨rfl, rfl⟩
    simp [erratum1Kernel, erratum1Bump]

private lemma erratum1Kernel_zero_right (a : ℝ≥0) : erratum1Kernel a 0 = a := by
  simp [erratum1Kernel, erratum1Bump]

private lemma erratum1Kernel_zero_left (b : ℝ≥0) : erratum1Kernel 0 b = b := by
  simp [erratum1Kernel, erratum1Bump]

private lemma erratum1Kernel_homogeneous (c a b : ℝ≥0) :
    erratum1Kernel (c * a) (c * b) = c * erratum1Kernel a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [erratum1Kernel, erratum1Bump]
  · rcases eq_or_ne (a + b) 0 with hab | hab
    · have ha : a = 0 := (add_eq_zero.mp hab).1
      have hb : b = 0 := (add_eq_zero.mp hab).2
      subst ha hb
      simp [erratum1Kernel, erratum1Bump]
    · have hcab : c * a + c * b ≠ 0 := by
        rw [← mul_add]
        exact mul_ne_zero hc hab
      have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
        exact_mod_cast pos_iff_ne_zero.mpr hab
      have hc_pos : (0 : ℝ) < (c : ℝ) := by
        exact_mod_cast pos_iff_ne_zero.mpr hc
      have hmax : max (c * a) (c * b) = c * max a b :=
        (Monotone.map_max (fun _ _ h ↦ mul_le_mul_of_nonneg_left h bot_le)).symm
      have hrat :
          1000 * ((c * a : ℝ≥0) : ℝ) ^ 4 * ((c * b : ℝ≥0) : ℝ) ^ 4 /
            (((c * a : ℝ≥0) : ℝ) + ((c * b : ℝ≥0) : ℝ)) ^ 7 =
          (c : ℝ) * (1000 * (a : ℝ) ^ 4 * (b : ℝ) ^ 4 / ((a : ℝ) + (b : ℝ)) ^ 7) := by
        push_cast
        have hne1 : (a : ℝ) + (b : ℝ) ≠ 0 := hab_pos.ne'
        have hne2 : (c : ℝ) * (a : ℝ) + (c : ℝ) * (b : ℝ) ≠ 0 := by
          have hfac : (c : ℝ) * (a : ℝ) + (c : ℝ) * (b : ℝ) = (c : ℝ) * ((a : ℝ) + (b : ℝ)) := by
            ring
          rw [hfac]
          exact mul_ne_zero hc_pos.ne' hne1
        field_simp [hne1, hne2]
      simp only [erratum1Kernel, erratum1Bump, hab, hcab, ↓reduceIte, hmax, hrat,
        Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe, mul_add]

private lemma erratum1Bump_coe_le (p : ℝ≥0 × ℝ≥0) :
    (erratum1Bump p : ℝ) ≤ 1000 * ((p.1 : ℝ) + (p.2 : ℝ)) := by
  by_cases hp : p.1 + p.2 = 0
  · simp only [erratum1Bump, hp, ↓reduceIte, NNReal.coe_zero]
    positivity
  · have hpos : (0 : ℝ) < (p.1 : ℝ) + (p.2 : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr hp
    have ha : (p.1 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := le_add_of_nonneg_right (NNReal.coe_nonneg p.2)
    have hb : (p.2 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := le_add_of_nonneg_left (NNReal.coe_nonneg p.1)
    have hdiv :
        1000 * (p.1 : ℝ) ^ 4 * (p.2 : ℝ) ^ 4 / ((p.1 : ℝ) + (p.2 : ℝ)) ^ 7 ≤
          1000 * ((p.1 : ℝ) + (p.2 : ℝ)) := by
      rw [div_le_iff₀ (pow_pos hpos 7)]
      calc
        1000 * (p.1 : ℝ) ^ 4 * (p.2 : ℝ) ^ 4
            ≤ 1000 * ((p.1 : ℝ) + (p.2 : ℝ)) ^ 4 * ((p.1 : ℝ) + (p.2 : ℝ)) ^ 4 := by
              gcongr
        _ = 1000 * ((p.1 : ℝ) + (p.2 : ℝ)) * ((p.1 : ℝ) + (p.2 : ℝ)) ^ 7 := by
              ring
    simp only [erratum1Bump, hp, ↓reduceIte]
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hdiv

private lemma erratum1Bump_continuous : Continuous erratum1Bump := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp₀ : p₀.1 + p₀.2 = 0
  · have hb0 : erratum1Bump p₀ = 0 := by simp [erratum1Bump, hp₀]
    rw [ContinuousAt, hb0, ← NNReal.tendsto_coe, NNReal.coe_zero]
    have hbound : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ 1000 * ((p.1 : ℝ) + (p.2 : ℝ))) :=
      continuous_const.mul ((NNReal.continuous_coe.comp continuous_fst).add
        (NNReal.continuous_coe.comp continuous_snd))
    have hlim0 : Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦ 1000 * ((p.1 : ℝ) + (p.2 : ℝ))) (𝓝 p₀) (𝓝 0) := by
      have h0 : 1000 * ((p₀.1 : ℝ) + (p₀.2 : ℝ)) = 0 := by
        have hcoe : ((p₀.1 + p₀.2 : ℝ≥0) : ℝ) = 0 := by simp [hp₀]
        push_cast at hcoe
        linarith
      simpa [h0] using (hbound.continuousAt (x := p₀)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun p ↦ NNReal.coe_nonneg _) erratum1Bump_coe_le
  · have hopen : IsOpen {p : ℝ≥0 × ℝ≥0 | p.1 + p.2 ≠ 0} :=
      isOpen_ne.preimage (continuous_fst.add continuous_snd)
    have heq : erratum1Bump =ᶠ[𝓝 p₀] fun p : ℝ≥0 × ℝ≥0 ↦
        Real.toNNReal (1000 * (p.1 : ℝ) ^ 4 * (p.2 : ℝ) ^ 4 / ((p.1 : ℝ) + (p.2 : ℝ)) ^ 7) := by
      filter_upwards [hopen.mem_nhds hp₀] with p hp
      simp [erratum1Bump, hp]
    refine ContinuousAt.congr ?_ heq.symm
    have hden : ((p₀.1 : ℝ) + (p₀.2 : ℝ)) ^ 7 ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast hp₀
    have hc1 : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_fst
    have hc2 : Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) :=
      NNReal.continuous_coe.comp continuous_snd
    exact continuous_real_toNNReal.continuousAt.comp
      ((((continuous_const.mul (hc1.pow 4)).mul (hc2.pow 4)).continuousAt).div
        (((hc1.add hc2).pow 7).continuousAt) hden)

private lemma erratum1Kernel_continuous :
    Continuous (fun p : ℝ≥0 × ℝ≥0 ↦ erratum1Kernel p.1 p.2) :=
  (continuous_fst.max continuous_snd).add erratum1Bump_continuous

private noncomputable def erratum1Fn :
    ∀ i : Fin 3, (pa chainGraph3 i → ℝ≥0) → ℝ≥0 → ℝ≥0
  | 0, _, z => z
  | 1, x, z => x ⟨0, zero_mem_pa_chainGraph3_one⟩ + z
  | 2, x, z => erratum1Kernel (x ⟨1, one_mem_pa_chainGraph3_two⟩) z

private lemma erratum1Fn_zero_isLocalStructuralFn : IsLocalStructuralFn (erratum1Fn 0) := by
  refine ⟨?_, continuous_snd, fun _ _ _ ↦ rfl, ?_⟩
  · intro x z
    refine ⟨fun hz ↦ ⟨?_, hz⟩, fun h ↦ h.2⟩
    funext u
    exact absurd u.2 (not_mem_pa_chainGraph3_zero u.1)
  · intro _ x z J keepNoise hJ
    rcases hJ with ⟨u, _⟩ | rfl
    · exact absurd u.2 (not_mem_pa_chainGraph3_zero u.1)
    · exact le_rfl

private lemma erratum1Fn_one_isLocalStructuralFn : IsLocalStructuralFn (erratum1Fn 1) := by
  refine ⟨?_, ((continuous_apply _).comp continuous_fst).add continuous_snd,
    fun c x z ↦ by simp [erratum1Fn, mul_add], ?_⟩
  · intro x z
    simp only [erratum1Fn, add_eq_zero]
    refine ⟨fun ⟨hx0, hz⟩ ↦ ⟨?_, hz⟩, fun ⟨hx, hz⟩ ↦ ⟨by rw [hx]; rfl, hz⟩⟩
    funext u
    have hu : u = ⟨0, zero_mem_pa_chainGraph3_one⟩ :=
      Subtype.ext (eq_zero_of_mem_pa_chainGraph3_one u.2)
    rw [hu, hx0]
    rfl
  · intro _ x z J keepNoise _
    simp only [erratum1Fn]
    apply add_le_add
    · by_cases hp : (⟨0, zero_mem_pa_chainGraph3_one⟩ : pa chainGraph3 1) ∈ J <;> simp [hp]
    · cases keepNoise <;> simp

private lemma erratum1Fn_two_isLocalStructuralFn : IsLocalStructuralFn (erratum1Fn 2) := by
  let p₁ : pa chainGraph3 2 := ⟨1, one_mem_pa_chainGraph3_two⟩
  refine ⟨?_, ?_, fun c x z ↦ erratum1Kernel_homogeneous c _ z, ?_⟩
  · intro x z
    simp only [erratum1Fn, erratum1Kernel_vanish_iff]
    refine ⟨fun ⟨hx1, hz⟩ ↦ ⟨?_, hz⟩, fun ⟨hx, hz⟩ ↦ ⟨by rw [hx]; rfl, hz⟩⟩
    funext u
    have hu : u = p₁ := Subtype.ext (eq_one_of_mem_pa_chainGraph3_two u.2)
    rw [hu, hx1]
    rfl
  · exact erratum1Kernel_continuous.comp
      (f := fun p : (pa chainGraph3 2 → ℝ≥0) × ℝ≥0 ↦ (p.1 p₁, p.2))
      (((continuous_apply p₁).comp continuous_fst).prodMk continuous_snd)
  · intro _ x z J keepNoise hJ
    change erratum1Kernel (if p₁ ∈ J then x p₁ else 0) (if keepNoise then z else 0) ≤
      erratum1Kernel (x p₁) z
    by_cases hp : p₁ ∈ J
    · cases keepNoise
      · simp only [hp, ↓reduceIte, Bool.false_eq_true, erratum1Kernel_zero_right]
        exact le_trans (le_max_left _ _) le_self_add
      · simp [hp]
    · cases keepNoise
      · exfalso
        rcases hJ with ⟨u, hu⟩ | hkn
        · have hu1 : u = p₁ := Subtype.ext (eq_one_of_mem_pa_chainGraph3_two u.2)
          exact hp (hu1 ▸ hu)
        · cases hkn
      · simp only [hp, ↓reduceIte, erratum1Kernel_zero_left]
        exact le_trans (le_max_right _ _) le_self_add

private lemma erratum1Fn_isLocalStructuralFn (i : Fin 3) :
    IsLocalStructuralFn (erratum1Fn i) := by
  fin_cases i
  · exact erratum1Fn_zero_isLocalStructuralFn
  · exact erratum1Fn_one_isLocalStructuralFn
  · exact erratum1Fn_two_isLocalStructuralFn

/-- **Erratum 1 counterexample (`Def:HT-HSCM` Property 5 and `main.tex` line 197)**:
On the chain DAG `0 → 1 → 2` (`V = Fin 3`), every local structural function satisfies all
five properties of `Def:HT-HSCM` (including coordinate deletion monotonicity), yet for
`e = ![2, 1, 1]` and `J = {1, 2}`, `ancestralAgg` evaluates to `3 + 81000 / 16384` at `e` and
`1 + 1000 / 128` at the coordinate-deleted vector `e_J`, so `F_{An(2)}(e) < F_{An(2)}(e_J)`. -/
theorem counterexample_deletionMono_not_preserved :
    ∃ (D : Digraph (Fin 3)) (hD : D.IsAcyclic)
      (f : ∀ i : Fin 3, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0)
      (e : An D 2 → ℝ≥0) (J : Finset (An D 2)),
      (∀ i, IsLocalStructuralFn (f i)) ∧
      ancestralAgg hD f 2 e < ancestralAgg hD f 2 (fun k ↦ if k ∈ J then e k else 0) := by
  classical
  let e : An chainGraph3 2 → ℝ≥0 := fun k ↦ (![2, 1, 1] : Fin 3 → ℝ≥0) k.1
  let J : Finset (An chainGraph3 2) :=
    Finset.univ.filter (fun k : An chainGraph3 2 ↦ k.1 = 1 ∨ k.1 = 2)
  refine ⟨chainGraph3, chainGraph3_isAcyclic, erratum1Fn, e, J, erratum1Fn_isLocalStructuralFn, ?_⟩
  have heval1 :
      ancestralAgg chainGraph3_isAcyclic erratum1Fn 2 e =
        3 + Real.toNNReal (81000 / 16384) := by
    rw [ancestralAgg_eq]
    simp only [erratum1Fn]
    rw [ancestralAgg_eq]
    simp only [erratum1Fn]
    rw [ancestralAgg_eq]
    simp only [erratum1Fn, erratum1Kernel, erratum1Bump, e, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have heval2 :
      ancestralAgg chainGraph3_isAcyclic erratum1Fn 2 (fun k ↦ if k ∈ J then e k else 0) =
        1 + Real.toNNReal (1000 / 128) := by
    rw [ancestralAgg_eq]
    simp only [erratum1Fn]
    rw [ancestralAgg_eq]
    simp only [erratum1Fn]
    rw [ancestralAgg_eq]
    have h0J : (⟨0, mem_An_chainGraph3_two 0⟩ : An chainGraph3 2) ∉ J := by simp [J]
    have h1J : (⟨1, mem_An_chainGraph3_two 1⟩ : An chainGraph3 2) ∈ J := by simp [J]
    have h2J : (⟨2, mem_An_chainGraph3_two 2⟩ : An chainGraph3 2) ∈ J := by simp [J]
    simp only [erratum1Fn, erratum1Kernel, erratum1Bump, h0J, h1J, h2J, ↓reduceIte, e,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  rw [heval1, heval2, ← NNReal.coe_lt_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by norm_num), Real.coe_toNNReal _ (by norm_num)]
  norm_num

end Erratum1

/-! ### 2. Erratum 2: `ℓ_p` Model AIR Does Not Agree with Linear SCM AIR for `p ≠ 1` -/

section Erratum2

private def diamondGraph4 : Digraph (Fin 4) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩

private noncomputable instance instFintypePaDiamondGraph4 (i : Fin 4) :
    Fintype (pa diamondGraph4 i) :=
  Fintype.ofFinite _

private lemma diamondGraph4_isAcyclic : diamondGraph4.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [diamondGraph4]

private lemma zero_mem_An_diamondGraph4_three : (0 : Fin 4) ∈ An diamondGraph4 3 := by
  rw [mem_An_iff]
  exact ReflTransGen.head (Or.inl ⟨rfl, rfl⟩)
    (ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

private lemma one_mem_An_diamondGraph4_three : (1 : Fin 4) ∈ An diamondGraph4 3 := by
  rw [mem_An_iff]
  exact ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma two_mem_An_diamondGraph4_three : (2 : Fin 4) ∈ An diamondGraph4 3 := by
  rw [mem_An_iff]
  exact ReflTransGen.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private lemma zero_mem_pa_diamondGraph4_one : (0 : Fin 4) ∈ pa diamondGraph4 1 := by
  rw [mem_pa_iff]; simp [diamondGraph4]

private lemma zero_mem_pa_diamondGraph4_two : (0 : Fin 4) ∈ pa diamondGraph4 2 := by
  rw [mem_pa_iff]; simp [diamondGraph4]

private lemma one_mem_pa_diamondGraph4_three : (1 : Fin 4) ∈ pa diamondGraph4 3 := by
  rw [mem_pa_iff]; simp [diamondGraph4]

private lemma two_mem_pa_diamondGraph4_three : (2 : Fin 4) ∈ pa diamondGraph4 3 := by
  rw [mem_pa_iff]; simp [diamondGraph4]

private lemma sum_pa_diamondGraph4_zero {M : Type*} [AddCommMonoid M]
    (g : pa diamondGraph4 0 → M) : ∑ u : pa diamondGraph4 0, g u = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp [diamondGraph4] at hv

private lemma sum_pa_diamondGraph4_one {M : Type*} [AddCommMonoid M]
    (g : pa diamondGraph4 1 → M) :
    ∑ u : pa diamondGraph4 1, g u = g ⟨0, zero_mem_pa_diamondGraph4_one⟩ := by
  let p₀ : pa diamondGraph4 1 := ⟨0, zero_mem_pa_diamondGraph4_one⟩
  refine Finset.sum_eq_single p₀ (fun u _ hu ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p₀) h)
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp_all [diamondGraph4, p₀]

private lemma sum_pa_diamondGraph4_two {M : Type*} [AddCommMonoid M]
    (g : pa diamondGraph4 2 → M) :
    ∑ u : pa diamondGraph4 2, g u = g ⟨0, zero_mem_pa_diamondGraph4_two⟩ := by
  let p₀ : pa diamondGraph4 2 := ⟨0, zero_mem_pa_diamondGraph4_two⟩
  refine Finset.sum_eq_single p₀ (fun u _ hu ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p₀) h)
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp_all [diamondGraph4, p₀]

private lemma sum_pa_diamondGraph4_three {M : Type*} [AddCommMonoid M]
    (g : pa diamondGraph4 3 → M) :
    ∑ u : pa diamondGraph4 3, g u =
      g ⟨1, one_mem_pa_diamondGraph4_three⟩ + g ⟨2, two_mem_pa_diamondGraph4_three⟩ := by
  let p₁ : pa diamondGraph4 3 := ⟨1, one_mem_pa_diamondGraph4_three⟩
  let p₂ : pa diamondGraph4 3 := ⟨2, two_mem_pa_diamondGraph4_three⟩
  refine Finset.sum_eq_add p₁ p₂ (by decide) (fun u _ ⟨hu1, hu2⟩ ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ p₁) h) (fun h ↦ absurd (Finset.mem_univ p₂) h)
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp_all [diamondGraph4, p₁, p₂]

private noncomputable def lpTwoFn (i : Fin 4) (x : pa diamondGraph4 i → ℝ≥0) (z : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (((∑ u : pa diamondGraph4 i, (x u : ℝ) ^ (2 : ℝ)) + (z : ℝ) ^ (2 : ℝ)) ^
    (1 / (2 : ℝ)))

private noncomputable def linearUnitFn (i : Fin 4) (x : pa diamondGraph4 i → ℝ≥0) (z : ℝ≥0) :
    ℝ≥0 :=
  (∑ u : pa diamondGraph4 i, x u) + z

/-- **Erratum 2 counterexample (Section 3.2 Example 3, `main.tex` lines 298 and 303–312)**:
On the diamond DAG (`V = Fin 4`, edges `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) with unit weights
(`c = 1`), the `ℓ_2` model (`p = 2`) has AIR entry `F_{0,3} = √2`, whereas the linear SCM has
AIR entry `F_{0,3} = 2`, and `√2 ≠ 2`. -/
theorem counterexample_lp_air_ne_linear :
    ∃ (D : Digraph (Fin 4)) (hD : D.IsAcyclic) (h03 : (0 : Fin 4) ∈ An D 3)
      (fLp fLin : ∀ i : Fin 4, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0),
      (ancestralAgg hD fLp 3 (Pi.single ⟨0, h03⟩ 1) : ℝ) = Real.sqrt 2 ∧
      (ancestralAgg hD fLin 3 (Pi.single ⟨0, h03⟩ 1) : ℝ) = 2 ∧
      Real.sqrt 2 ≠ 2 := by
  classical
  let e₀ : An diamondGraph4 3 → ℝ≥0 := Pi.single ⟨0, zero_mem_An_diamondGraph4_three⟩ 1
  have h1_ne : (⟨1, one_mem_An_diamondGraph4_three⟩ : An diamondGraph4 3) ≠
      ⟨0, zero_mem_An_diamondGraph4_three⟩ := by decide
  have h2_ne : (⟨2, two_mem_An_diamondGraph4_three⟩ : An diamondGraph4 3) ≠
      ⟨0, zero_mem_An_diamondGraph4_three⟩ := by decide
  have h3_ne : (⟨3, self_mem_An diamondGraph4 3⟩ : An diamondGraph4 3) ≠
      ⟨0, zero_mem_An_diamondGraph4_three⟩ := by decide
  refine ⟨diamondGraph4, diamondGraph4_isAcyclic, zero_mem_An_diamondGraph4_three,
    lpTwoFn, linearUnitFn, ?_, ?_, ?_⟩
  · have hlp0 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 0
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_mem_An zero_mem_An_diamondGraph4_three k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, sum_pa_diamondGraph4_zero, e₀, Pi.single_apply, reduceIte,
        NNReal.coe_one]
      norm_num
    have hlp1 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 1
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp one_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, sum_pa_diamondGraph4_one]
      rw [hlp0]
      simp only [e₀, Pi.single_eq_of_ne h1_ne, NNReal.coe_one, NNReal.coe_zero]
      norm_num
    have hlp2 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 2
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp two_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, sum_pa_diamondGraph4_two]
      rw [hlp0]
      simp only [e₀, Pi.single_eq_of_ne h2_ne, NNReal.coe_one, NNReal.coe_zero]
      norm_num
    rw [ancestralAgg_eq]
    simp only [lpTwoFn, sum_pa_diamondGraph4_three, hlp1, hlp2, e₀, Pi.single_eq_of_ne h3_ne,
      NNReal.coe_one, NNReal.coe_zero]
    have htwo : ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ) + (0 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        Real.sqrt 2 := by
      norm_num [Real.sqrt_eq_rpow]
    rw [htwo, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  · have hlin0 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 0
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_mem_An zero_mem_An_diamondGraph4_three k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, sum_pa_diamondGraph4_zero, e₀, Pi.single_apply, reduceIte,
        zero_add]
    have hlin1 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 1
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp one_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, sum_pa_diamondGraph4_one]
      rw [hlin0]
      simp only [e₀, Pi.single_eq_of_ne h1_ne, add_zero]
    have hlin2 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 2
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp two_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, sum_pa_diamondGraph4_two]
      rw [hlin0]
      simp only [e₀, Pi.single_eq_of_ne h2_ne, add_zero]
    rw [ancestralAgg_eq]
    simp only [linearUnitFn, sum_pa_diamondGraph4_three, hlin1, hlin2, e₀,
      Pi.single_eq_of_ne h3_ne, add_zero]
    norm_num
  · intro h
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

end Erratum2

/-! ### 3. Erratum 3: Algorithm 1 (`alg:findF`) Requires `α`-Powered Updates -/

section Erratum3

private def edgeGraph2 : Digraph (Fin 2) :=
  ⟨fun u v ↦ u = 0 ∧ v = 1⟩

private noncomputable instance instFintypePaEdgeGraph2 (i : Fin 2) :
    Fintype (pa edgeGraph2 i) :=
  Fintype.ofFinite _

private lemma edgeGraph2_isAcyclic : edgeGraph2.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [edgeGraph2]

private lemma zero_mem_An_edgeGraph2_one : (0 : Fin 2) ∈ An edgeGraph2 1 := by
  rw [mem_An_iff]
  exact ReflTransGen.single ⟨rfl, rfl⟩

private lemma zero_mem_pa_edgeGraph2_one : (0 : Fin 2) ∈ pa edgeGraph2 1 := by
  rw [mem_pa_iff]; simp [edgeGraph2]

private lemma sum_pa_edgeGraph2_zero {M : Type*} [AddCommMonoid M]
    (g : pa edgeGraph2 0 → M) : ∑ u : pa edgeGraph2 0, g u = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp [edgeGraph2] at hv

private lemma sum_pa_edgeGraph2_one {M : Type*} [AddCommMonoid M]
    (g : pa edgeGraph2 1 → M) :
    ∑ u : pa edgeGraph2 1, g u = g ⟨0, zero_mem_pa_edgeGraph2_one⟩ := by
  let p₀ : pa edgeGraph2 1 := ⟨0, zero_mem_pa_edgeGraph2_one⟩
  refine Finset.sum_eq_single p₀ (fun u _ hu ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p₀) h)
  rcases u with ⟨v, hv⟩
  rw [mem_pa_iff] at hv
  fin_cases v <;> simp_all [edgeGraph2, p₀]

private noncomputable def edgeLinearUnitFn (i : Fin 2) (x : pa edgeGraph2 i → ℝ≥0) (z : ℝ≥0) :
    ℝ≥0 :=
  (∑ u : pa edgeGraph2 i, x u) + z

private lemma edgeLinearUnitFn_agg_zero :
    ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨0, zero_mem_An_edgeGraph2_one⟩ 1) = 1 := by
  classical
  rw [ancestralAgg_eq]
  have h10 : (⟨1, self_mem_An edgeGraph2 1⟩ : An edgeGraph2 1) ≠
      ⟨0, zero_mem_An_edgeGraph2_one⟩ := by decide
  simp only [edgeLinearUnitFn, sum_pa_edgeGraph2_one, Pi.single_eq_of_ne h10, add_zero]
  rw [ancestralAgg_eq]
  simp [edgeLinearUnitFn, sum_pa_edgeGraph2_zero, Pi.single_apply]

private lemma edgeLinearUnitFn_agg_one :
    ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨1, self_mem_An edgeGraph2 1⟩ 1) = 1 := by
  classical
  rw [ancestralAgg_eq]
  simp only [edgeLinearUnitFn, sum_pa_edgeGraph2_one, Pi.single_apply, reduceIte]
  rw [ancestralAgg_eq]
  simp [edgeLinearUnitFn, sum_pa_edgeGraph2_zero]

private lemma AnFinset_edgeGraph2_inter :
    AnFinset edgeGraph2 0 ∩ AnFinset edgeGraph2 1 = {0} := by
  ext h
  simp only [Finset.mem_inter, mem_AnFinset_iff, mem_An_iff, Finset.mem_singleton]
  fin_cases h
  · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨ReflTransGen.refl, ReflTransGen.single ⟨rfl, rfl⟩⟩⟩
  · refine ⟨fun ⟨h10, _⟩ ↦ ?_, fun h10 ↦ by cases h10⟩
    rcases reflTransGen_iff_eq_or_transGen.mp h10 with h | h
    · exact h.symm
    · exact absurd h (edgeGraph2_isAcyclic.not_transGen_symm (TransGen.single ⟨rfl, rfl⟩))

/-- **Erratum 3 counterexample (Algorithm  line 441 and Proposition
 lines 480–483)**:
On `0 → 1` (`V = Fin 2`) with unit linear weights and tail index `α = 2`, the standardized AIR
entry is `F̃_{0,1} = 1 / √2` and `Γ*_{1,0} = ∑_{h ∈ An(0) ∩ An(1)} F̃_{h,1}^2 = 1 / 2`. At root
node `j = 0` (`an(0) = ∅`), the unpowered update `Γ*_{1,0} - 0 = 1 / 2` disagrees with `F̃_{0,1}`,
whereas the `α`-powered update `(Γ*_{1,0} - 0)^(1 / 2)` recovers `1 / √2`. -/
theorem counterexample_alg_unpowered_update :
    ∃ (D : Digraph (Fin 2)) (hD : D.IsAcyclic)
      (h01 : (0 : Fin 2) ∈ An D 1) (h11 : (1 : Fin 2) ∈ An D 1)
      (f : ∀ i : Fin 2, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0),
      let F01 : ℝ := (ancestralAgg hD f 1 (Pi.single ⟨0, h01⟩ 1) : ℝ)
      let F11 : ℝ := (ancestralAgg hD f 1 (Pi.single ⟨1, h11⟩ 1) : ℝ)
      let Ftilde01 : ℝ := F01 / (F01 ^ (2 : ℝ) + F11 ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      let gamma10 : ℝ :=
        ∑ h ∈ AnFinset D 0 ∩ AnFinset D 1,
          (by
            classical
            exact if hh : h ∈ An D 1 then
              ((ancestralAgg hD f 1 (Pi.single ⟨h, hh⟩ 1) : ℝ) /
                (F01 ^ (2 : ℝ) + F11 ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)
            else 0)
      Ftilde01 = 1 / Real.sqrt 2 ∧
      gamma10 = 1 / 2 ∧
      gamma10 - 0 ≠ Ftilde01 ∧
      (gamma10 - 0) ^ (1 / (2 : ℝ)) = Ftilde01 := by
  refine ⟨edgeGraph2, edgeGraph2_isAcyclic, zero_mem_An_edgeGraph2_one,
    self_mem_An edgeGraph2 1, edgeLinearUnitFn, ?_⟩
  dsimp only
  rw [AnFinset_edgeGraph2_inter, Finset.sum_singleton]
  split_ifs with h0
  swap
  · exact absurd zero_mem_An_edgeGraph2_one h0
  rw [edgeLinearUnitFn_agg_zero, edgeLinearUnitFn_agg_one, NNReal.coe_one]
  have hden : ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt 2 := by
    norm_num [Real.sqrt_eq_rpow]
  have hFtilde : (1 : ℝ) / ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      1 / Real.sqrt 2 := by rw [hden]
  have hgamma : ((1 : ℝ) / Real.sqrt 2) ^ (2 : ℝ) = 1 / 2 := by
    rw [Real.rpow_two, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨hFtilde, ?_, ?_, ?_⟩
  · rw [hFtilde, hgamma]
  · rw [hFtilde, hgamma]
    intro h
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  · rw [hFtilde, hgamma, sub_zero, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

end Erratum3

end Papers.arxiv_2604_04118
