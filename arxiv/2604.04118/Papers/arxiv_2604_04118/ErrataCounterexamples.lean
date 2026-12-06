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

public import Papers.arxiv_2604_04118.Identifiability
public import Papers.arxiv_2604_04118.LpAndNonVacuity

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# Counterexamples to Four Mathematical Discrepancies in `arXiv:2604.04118`

Formal compiling counterexamples under standard Lean axioms for the four mathematical
discrepancies identified in `main.tex`:

1. `Papers.arxiv_2604_04118.counterexample_deletionMono_not_preserved`:
   In Definition 1 (Property 5) and `main.tex` line 197, coordinate deletion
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
   In Algorithm 1 (line 441) and Proposition 10 (lines 480–483),
   the update omits the `α`-th power; on a genuine `HTHSCM` over `0 → 1` (`V = Fin 2`) with
   unit linear weights and `α = 2` (`Pareto(1, 2)` noise), `F̃_{0,1} = 1 / √2` and
   `Γ*_{1,0} = 1 / 2`, so the unpowered Algorithm 1 update yields `1 / 2 ≠ 1 / √2`, whereas the
   `α`-powered update recovers `1 / √2`.
4. `Papers.arxiv_2604_04118.counterexample_zero_weight_not_localStructuralFn`:
   In Section 3.2 Examples 1–3 (`main.tex` lines 244, 271, 298), coefficients `c_{hi} ≥ 0` are
   stated, whereas Definition 1 Property 2 (`vanish_iff_zero`) fails whenever `c_{hi} = 0`.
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
  lpLocalFn 2 (fun _ : pa diamondGraph4 i ↦ (1 : ℝ≥0)) x z

private noncomputable def linearUnitFn (i : Fin 4) (x : pa diamondGraph4 i → ℝ≥0) (z : ℝ≥0) :
    ℝ≥0 :=
  linearLocalFn (fun _ : pa diamondGraph4 i ↦ (1 : ℝ≥0)) x z

/-- **Erratum 2 counterexample (Section 3.2 Example 3, `main.tex` lines 298 and 303–312)**:
On the diamond DAG (`V = Fin 4`, edges `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) with unit weights
(`c = 1`), the `ℓ_2` model (`p = 2`) has AIR entry `F_{0,3} = √2`, whereas the linear SCM has
AIR entry `F_{0,3} = 2`, and `√2 ≠ 2`. -/
theorem counterexample_lp_air_ne_linear :
    ∃ (D : Digraph (Fin 4)) (_ : ∀ v, Fintype (pa D v))
      (hD : D.IsAcyclic) (h03 : (0 : Fin 4) ∈ An D 3),
      let fLp := fun i : Fin 4 ↦ lpLocalFn 2 (fun _ : pa D i ↦ (1 : ℝ≥0))
      let fLin := fun i : Fin 4 ↦ linearLocalFn (fun _ : pa D i ↦ (1 : ℝ≥0))
      (∀ i, IsLocalStructuralFn (fLp i)) ∧
      (∀ i, IsLocalStructuralFn (fLin i)) ∧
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
  refine ⟨diamondGraph4, instFintypePaDiamondGraph4, diamondGraph4_isAcyclic,
    zero_mem_An_diamondGraph4_three, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ ↦ isLocalStructuralFn_lpLocalFn (by norm_num) fun _ ↦ zero_lt_one
  · exact fun _ ↦ isLocalStructuralFn_linearLocalFn fun _ ↦ zero_lt_one
  · change (ancestralAgg diamondGraph4_isAcyclic lpTwoFn 3 e₀ : ℝ) = Real.sqrt 2
    have hlp0 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 0
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_mem_An zero_mem_An_diamondGraph4_three k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, lpLocalFn_apply, one_mul, sum_pa_diamondGraph4_zero, e₀,
        Pi.single_apply, reduceIte, NNReal.coe_one]
      norm_num
    have hlp1 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 1
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp one_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, lpLocalFn_apply, sum_pa_diamondGraph4_one]
      rw [hlp0]
      simp only [e₀, Pi.single_eq_of_ne h1_ne, NNReal.coe_one, NNReal.coe_zero]
      norm_num
    have hlp2 :
        ancestralAgg diamondGraph4_isAcyclic lpTwoFn 2
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp two_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [lpTwoFn, lpLocalFn_apply, sum_pa_diamondGraph4_two]
      rw [hlp0]
      simp only [e₀, Pi.single_eq_of_ne h2_ne, NNReal.coe_one, NNReal.coe_zero]
      norm_num
    rw [ancestralAgg_eq]
    simp only [lpTwoFn, lpLocalFn_apply, one_mul, sum_pa_diamondGraph4_three, hlp1, hlp2, e₀,
      Pi.single_eq_of_ne h3_ne, NNReal.coe_one, NNReal.coe_zero]
    have htwo : ((1 : ℝ) ^ (2 : ℝ) + (1 : ℝ) ^ (2 : ℝ) + (0 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        Real.sqrt 2 := by
      norm_num [Real.sqrt_eq_rpow]
    rw [htwo, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  · change (ancestralAgg diamondGraph4_isAcyclic linearUnitFn 3 e₀ : ℝ) = 2
    have hlin0 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 0
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_mem_An zero_mem_An_diamondGraph4_three k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, linearLocalFn_apply, one_mul, sum_pa_diamondGraph4_zero, e₀,
        Pi.single_apply, reduceIte, zero_add]
    have hlin1 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 1
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp one_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, linearLocalFn_apply, one_mul, sum_pa_diamondGraph4_one]
      rw [hlin0]
      simp only [e₀, Pi.single_eq_of_ne h1_ne, add_zero]
    have hlin2 :
        ancestralAgg diamondGraph4_isAcyclic linearUnitFn 2
          (fun k ↦ e₀ ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp two_mem_pa_diamondGraph4_three)
            k.2⟩) = 1 := by
      rw [ancestralAgg_eq]
      simp only [linearUnitFn, linearLocalFn_apply, one_mul, sum_pa_diamondGraph4_two]
      rw [hlin0]
      simp only [e₀, Pi.single_eq_of_ne h2_ne, add_zero]
    rw [ancestralAgg_eq]
    simp only [linearUnitFn, linearLocalFn_apply, one_mul, sum_pa_diamondGraph4_three, hlin1,
      hlin2, e₀, Pi.single_eq_of_ne h3_ne, add_zero]
    norm_num
  · intro h
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

end Erratum2

/-! ### 3. Erratum 3: Algorithm 1 (`alg:findF`) Requires `α`-Powered Updates -/

section Erratum3

open MeasureTheory ProbabilityTheory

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
  linearLocalFn (fun _ : pa edgeGraph2 i ↦ (1 : ℝ≥0)) x z

private lemma edgeLinearUnitFn_agg_zero :
    ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨0, zero_mem_An_edgeGraph2_one⟩ 1) = 1 := by
  classical
  rw [ancestralAgg_eq]
  have h10 : (⟨1, self_mem_An edgeGraph2 1⟩ : An edgeGraph2 1) ≠
      ⟨0, zero_mem_An_edgeGraph2_one⟩ := by decide
  simp only [edgeLinearUnitFn, linearLocalFn_apply, one_mul, sum_pa_edgeGraph2_one,
    Pi.single_eq_of_ne h10, add_zero]
  rw [ancestralAgg_eq]
  simp [edgeLinearUnitFn, linearLocalFn_apply, sum_pa_edgeGraph2_zero, Pi.single_apply]

private lemma edgeLinearUnitFn_agg_one :
    ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨1, self_mem_An edgeGraph2 1⟩ 1) = 1 := by
  classical
  rw [ancestralAgg_eq]
  simp only [edgeLinearUnitFn, linearLocalFn_apply, one_mul, sum_pa_edgeGraph2_one,
    Pi.single_apply, reduceIte]
  rw [ancestralAgg_eq]
  simp [edgeLinearUnitFn, linearLocalFn_apply, sum_pa_edgeGraph2_zero]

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

private lemma AnFinset_edgeGraph2_one : AnFinset edgeGraph2 1 = {0, 1} := by
  ext h
  simp only [mem_AnFinset_iff, mem_An_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases h
  · exact iff_of_true (ReflTransGen.single ⟨rfl, rfl⟩) (Or.inl rfl)
  · exact iff_of_true ReflTransGen.refl (Or.inr rfl)

private lemma an_edgeGraph2_zero : an edgeGraph2 0 = ∅ := by
  ext h
  simp only [mem_an_iff, Set.mem_empty_iff_false, iff_false]
  intro htrans
  have hle : h ∈ An edgeGraph2 0 := mem_An_iff.mpr htrans.to_reflTransGen
  have hne : h ≠ 0 := fun heq ↦ edgeGraph2_isAcyclic.not_transGen_self 0 (heq ▸ htrans)
  fin_cases h
  · exact hne rfl
  · rcases reflTransGen_iff_eq_or_transGen.mp (mem_An_iff.mp hle) with h | h
    · exact absurd h.symm (by decide)
    · exact edgeGraph2_isAcyclic.not_transGen_symm (TransGen.single ⟨rfl, rfl⟩) h

private lemma nullSingletonClass_pareto2 :
    NullSingletonClass (ProbabilityTheory.paretoMeasure (1 : ℝ) 2) := by
  refine ⟨fun x ↦ ?_⟩
  have hac : ProbabilityTheory.paretoMeasure (1 : ℝ) 2 ≪ volume := by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _
  exact hac (measure_singleton x)

private lemma nullSingletonClass_add_indep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hY : Measurable Y)
    (hZ : Measurable Z) (hind : IndepFun Y Z μ) [NullSingletonClass (μ.map Z)] :
    NullSingletonClass (μ.map (Y + Z)) := by
  refine ⟨fun c ↦ ?_⟩
  have hYZ : Measurable (fun ω ↦ (Y ω, Z ω)) := hY.prodMk hZ
  have hset_eq : (Y + Z) ⁻¹' {c} = (fun ω ↦ (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c} := by
    ext ω; simp
  have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = c} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [Measure.map_apply (hY.add hZ) (measurableSet_singleton c), hset_eq,
    ← Measure.map_apply hYZ hmeas_diag,
    hind.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
    Measure.prod_apply hmeas_diag]
  have hzero : (fun y ↦ (μ.map Z) (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c})) = fun _ ↦ 0 := by
    funext y
    have hpre : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c} = {c - y} := by
      ext z; simp [eq_sub_iff_add_eq']
    rw [hpre, measure_singleton]
  rw [hzero, lintegral_zero]

private noncomputable def edgeNoise (i : Fin 2) (ω : Fin 2 → ℝ) : ℝ≥0 :=
  Real.toNNReal (ω i)

private noncomputable def edgeVar : Fin 2 → (Fin 2 → ℝ) → ℝ≥0
  | 0, ω => edgeNoise 0 ω
  | 1, ω => edgeNoise 0 ω + edgeNoise 1 ω

private lemma edge_iid_noise :
    ProbabilityTheory.IsIIDSample (fun i (ω : Fin 2 → ℝ) ↦ (edgeNoise i ω : ℝ))
      (ProbabilityTheory.paretoMeasure 1 2)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.paretoMeasure 1 2) := by
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 2
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hcoord : ProbabilityTheory.IsIIDSample (fun (i : Fin 2) (ω : Fin 2 → ℝ) ↦ ω i) ν μ := by
    rw [ProbabilityTheory.isIIDSample_iff]
    refine ⟨ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 2 ↦ (id : ℝ → ℝ))
        fun _ ↦ aemeasurable_id,
      fun i ↦ measurable_pi_apply i,
      fun i ↦ ?_⟩
    simp [μ, Measure.pi_map_eval]
  let φ : ℝ → ℝ := fun x ↦ (Real.toNNReal x : ℝ)
  have hφ_meas : Measurable φ :=
    NNReal.continuous_coe.measurable.comp (measurable_id.max measurable_const).subtype_mk
  have hcomp := hcoord.comp_measurable hφ_meas
  have hmap_ν : Measure.map φ ν = ν := by
    have hae : φ =ᶠ[ae ν] id := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      dsimp only [φ, id_eq]
      exact Real.coe_toNNReal x hx0
    rw [Measure.map_congr hae, Measure.map_id]
  simpa only [φ, edgeNoise, Function.comp_def, hmap_ν] using hcomp

private lemma edge_rv_noise (i : Fin 2) :
    IsRVPos (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.paretoMeasure 1 2)
      (fun ω ↦ (edgeNoise i ω : ℝ)) 2 := by
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 2
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hiid := edge_iid_noise
  rw [isRVPos_iff_exists_slowlyVarying]
  refine ⟨by norm_num, hiid.measurable i, fun _ ↦ NNReal.coe_nonneg _, fun _ ↦ 1,
    Asymptotics.isSlowlyVarying_const zero_lt_one, ?_⟩
  have heq : (fun x ↦ μ.real {ω | x < (edgeNoise i ω : ℝ)}) =ᶠ[atTop]
      fun x : ℝ ↦ 1 * x ^ (-(2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpre : {ω : Fin 2 → ℝ | x < (edgeNoise i ω : ℝ)} =
        (fun ω ↦ (edgeNoise i ω : ℝ)) ⁻¹' Set.Ioi x := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hiid.measurable i) measurableSet_Ioi,
      hiid.map_eq i, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) x,
      ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hx))]
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [sub_sub_cancel, one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, one_mul]
  exact Filter.EventuallyEq.isEquivalent heq

/-- **Erratum 3 counterexample (Algorithm 1 line 441 and Proposition 10 lines 480–483)**:
On an explicit `HTHSCM` over `0 → 1` (`V = Fin 2`) with unit linear weights and tail index
`α = 2` (`Pareto(1, 2)` noise), `F̃_{0,1} = 1 / √2` and `Γ*_{1,0} = 1 / 2`. At root node `j = 0`
(`an(0) = ∅`), the unpowered Algorithm 1 recursion `recoverStdAirFromCTC 1 Γ*` produces
`1 / 2 ≠ F̃_{0,1}`, whereas the `α`-powered recursion `recoverStdAirFromCTC α Γ*` recovers
`F̃_{0,1}`. -/
theorem counterexample_alg_unpowered_update :
    ∃ M : HTHSCM (Fin 2) (Fin 2 → ℝ)
        (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.paretoMeasure 1 2),
      M.α = 2 ∧
      an M.D 0 = ∅ ∧
      M.stdAirMatrix 0 1 = 1 / Real.sqrt 2 ∧
      M.stdCTCMatrix 1 0 = 1 / 2 ∧
      recoverStdAirFromCTC 1 M.stdCTCMatrix 0 1 = 1 / 2 ∧
      recoverStdAirFromCTC 1 M.stdCTCMatrix 0 1 ≠ M.stdAirMatrix 0 1 ∧
      recoverStdAirFromCTC M.α M.stdCTCMatrix 0 1 = M.stdAirMatrix 0 1 := by
  classical
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 2
  let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hiid := edge_iid_noise
  have hμ : IsProbabilityMeasure μ := hiid.isProbabilityMeasure_left
  let M : HTHSCM (Fin 2) (Fin 2 → ℝ) μ :=
    { D := edgeGraph2
      acyclic := edgeGraph2_isAcyclic
      nonempty := inferInstance
      α := 2
      α_pos := by norm_num
      noiseLaw := ν
      ε := edgeNoise
      iid_ε := hiid
      rv_ε := edge_rv_noise
      f := edgeLinearUnitFn
      local_fn := fun _ ↦ isLocalStructuralFn_linearLocalFn fun _ ↦ zero_lt_one
      X := edgeVar
      structural_eq := by
        intro i ω
        fin_cases i
        · change edgeVar 0 ω = edgeLinearUnitFn 0 _ (edgeNoise 0 ω)
          simp only [edgeVar, edgeLinearUnitFn, linearLocalFn_apply, one_mul,
            sum_pa_edgeGraph2_zero, zero_add]
        · change edgeVar 1 ω = edgeLinearUnitFn 1 _ (edgeNoise 1 ω)
          simp only [edgeVar, edgeLinearUnitFn, linearLocalFn_apply, one_mul,
            sum_pa_edgeGraph2_one]
      continuous_cdf := by
        intro i
        have hmeas_ε : ∀ k : Fin 2, Measurable (fun ω : Fin 2 → ℝ ↦ (edgeNoise k ω : ℝ)) :=
          hiid.measurable
        fin_cases i
        · change Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (edgeVar 0 ω : ℝ)))
          rw [show (μ.map fun ω ↦ (edgeVar 0 ω : ℝ)) = ν from hiid.map_eq 0]
          have : NullSingletonClass ν := nullSingletonClass_pareto2
          exact Measure.continuous_cdf_of_noAtoms ν
        · change Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (edgeVar 1 ω : ℝ)))
          have hfun1 : (fun ω : Fin 2 → ℝ ↦ (edgeVar 1 ω : ℝ)) =
              (fun ω ↦ (edgeNoise 0 ω : ℝ)) + (fun ω ↦ (edgeNoise 1 ω : ℝ)) := by
            ext ω; simp [edgeVar]
          have hind01 : IndepFun (fun ω ↦ (edgeNoise 0 ω : ℝ))
              (fun ω ↦ (edgeNoise 1 ω : ℝ)) μ :=
            hiid.iIndepFun.indepFun (show (0 : Fin 2) ≠ 1 by decide)
          have hnull1 : NullSingletonClass (μ.map fun ω ↦ (edgeNoise 1 ω : ℝ)) := by
            rw [hiid.map_eq 1]; exact nullSingletonClass_pareto2
          rw [hfun1]
          have hnull_sum : NullSingletonClass (μ.map ((fun ω ↦ (edgeNoise 0 ω : ℝ)) +
              (fun ω ↦ (edgeNoise 1 ω : ℝ)))) :=
            nullSingletonClass_add_indep (hmeas_ε 0) (hmeas_ε 1) hind01
          exact Measure.continuous_cdf_of_noAtoms _ }
  have hair01 : M.airMatrix 0 1 = 1 := by
    rw [M.airMatrix_of_mem_An zero_mem_An_edgeGraph2_one]
    change (ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨0, zero_mem_An_edgeGraph2_one⟩ 1) : ℝ) = 1
    rw [edgeLinearUnitFn_agg_zero, NNReal.coe_one]
  have hair11 : M.airMatrix 1 1 = 1 := by
    rw [M.airMatrix_of_mem_An (self_mem_An edgeGraph2 1)]
    change (ancestralAgg edgeGraph2_isAcyclic edgeLinearUnitFn 1
      (Pi.single ⟨1, self_mem_An edgeGraph2 1⟩ 1) : ℝ) = 1
    rw [edgeLinearUnitFn_agg_one, NNReal.coe_one]
  have hstd01_rpow : M.stdAirMatrix 0 1 ^ (2 : ℝ) = 1 / 2 := by
    rw [show (2 : ℝ) = M.α from rfl, M.stdAirMatrix_rpow_eq_div 0 1,
      M.sum_airMatrix_rpow_eq_finset_An 1, AnFinset_edgeGraph2_one, Finset.sum_pair (by decide),
      hair01, hair11]
    norm_num
  have hstd01 : M.stdAirMatrix 0 1 = 1 / Real.sqrt 2 := by
    have hsq : M.stdAirMatrix 0 1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      rw [← Real.rpow_two, hstd01_rpow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (sq_eq_sq₀ (M.stdAirMatrix_nonneg 0 1) (by positivity)).mp hsq
  have hctc10 : M.stdCTCMatrix 1 0 = 1 / 2 := by
    rw [M.stdCTCMatrix_apply, M.stdCTC_eq_sum_stdAirMatrix_rpow]
    change ∑ h ∈ AnFinset edgeGraph2 0 ∩ AnFinset edgeGraph2 1, M.stdAirMatrix h 1 ^ (2 : ℝ) = 1 / 2
    rw [AnFinset_edgeGraph2_inter, Finset.sum_singleton, hstd01_rpow]
  have hunpow : recoverStdAirFromCTC 1 M.stdCTCMatrix 0 1 = 1 / 2 := by
    rw [M.recoverStdAirFromCTC_one_apply_stdCTCMatrix 0 1]
    exact hstd01_rpow
  refine ⟨M, rfl, an_edgeGraph2_zero, hstd01, hctc10, hunpow, ?_,
    M.recoverStdAirFromCTC_apply_stdCTCMatrix 0 1⟩
  rw [hunpow, hstd01]
  intro h
  have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) h
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

end Erratum3

/-! ### 4. Erratum 4: Zero Edge Weights Violate Definition 1 Property 2 -/

section Erratum4

/-- **Erratum 4 counterexample (Section 3.2 Examples 1–3, `main.tex` lines 244, 271, 298)**:
When a parent edge weight vanishes (`c = 0`), none of `linearLocalFn c`, `maxLinearLocalFn c`,
or `lpLocalFn p c` (`p > 0`) vanishes only at the origin (`Definition 1`, Property 2), so
`IsLocalStructuralFn` fails. -/
theorem counterexample_zero_weight_not_localStructuralFn {p : ℝ} (hp : 0 < p) :
    let c : Fin 1 → ℝ≥0 := 0
    ¬ IsLocalStructuralFn (linearLocalFn c) ∧
    ¬ IsLocalStructuralFn (maxLinearLocalFn c) ∧
    ¬ IsLocalStructuralFn (lpLocalFn p c) := by
  dsimp only
  let x : Fin 1 → ℝ≥0 := Pi.single 0 1
  have hx0 : x ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp [x] at this
  refine ⟨fun hf ↦ hx0 ((hf.vanish_iff_zero x 0).mp ?_).1,
    fun hf ↦ hx0 ((hf.vanish_iff_zero x 0).mp ?_).1,
    fun hf ↦ hx0 ((hf.vanish_iff_zero x 0).mp ?_).1⟩
  · simp [linearLocalFn_apply]
  · simp [maxLinearLocalFn_apply]
  · simp [lpLocalFn_apply, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

end Erratum4

end Papers.arxiv_2604_04118
