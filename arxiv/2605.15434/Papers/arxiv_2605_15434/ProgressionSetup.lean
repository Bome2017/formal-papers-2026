module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Preliminaries

import PaperLib.NumberTheory.Farey.ModularHyperbola

/-!
# Arithmetic Progression Decompositions for the Quadratic Determinant Equation

This module formalizes the arithmetic progression parameterizations and exact main-term and
error-term decompositions for additive-type ($a x + b y = h$) and difference-type
($a x - b y = h$) positive integer solutions in $\{1, \dots, N\}^4$ (`arXiv:2605.15434v1`), under
standard Lean axioms.

## Main declarations

- **Additive progression parameters and identities**: `addBaseB`, `addBaseA`, `one_le_addBaseB`,
  `addBaseB_le`, `addBaseA_mul_add_addBaseB_mul`, `addLowerU`, `addUpperV`,
  `addUpperV_sub_addLowerU`, and the modular sawtooth identities `sawtooth_addUpperV_left`,
  `sawtooth_addUpperV_right`, `sawtooth_addLowerU_left`, `sawtooth_addLowerU_right`.
- **Additive main-term and error-term decomposition**: `addMainTerm`, `addErrorTerm`, and
  `addSolCount_eq_addMainTerm_add_addErrorTerm`.
- **Difference progression parameters and identities**: `diffBaseB`, `diffBaseA`,
  `one_le_diffBaseB`, `diffBaseB_le`, `diffBaseA_mul_sub_diffBaseB_mul`, `diffLowerU`,
  `diffUpperV`, the repaired shift identity `diffUpperV_sub_diffLowerU` together with the
  counterexample `not_diffUpperV_sub_diffLowerU_paper`, and the modular sawtooth identities
  `sawtooth_diffUpperV_left`, `sawtooth_diffUpperV_right`, `sawtooth_diffLowerU_left`,
  `sawtooth_diffLowerU_right`.
- **Difference main-term and error-term decomposition**: `diffMainTerm`, `diffErrorTerm`, and
  `diffSolCount_eq_diffMainTerm_add_diffErrorTerm`.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 3: `addBaseB`, `addBaseA`, `addLowerU`, `addUpperV`, `addUpperV_sub_addLowerU`,
  `addMainTerm`, `addErrorTerm`, and `addSolCount_eq_addMainTerm_add_addErrorTerm`.
- Section 4: `diffBaseB`, `diffBaseA`, `diffLowerU`, `diffUpperV`, `diffUpperV_sub_diffLowerU`,
  `not_diffUpperV_sub_diffLowerU_paper`, `diffMainTerm`, `diffErrorTerm`, and
  `diffSolCount_eq_diffMainTerm_add_diffErrorTerm`.
- Sections 6 and 8: modular sawtooth congruence identities `sawtooth_addUpperV_left`,
  `sawtooth_addUpperV_right`, `sawtooth_addLowerU_left`, `sawtooth_addLowerU_right`,
  `sawtooth_diffUpperV_left`, `sawtooth_diffUpperV_right`, `sawtooth_diffLowerU_left`, and
  `sawtooth_diffLowerU_right`.

## Formalization notes

In Section 4 of `arXiv:2605.15434v1`, the shifted endpoint expressions
$V' = V + a_0 / v$ and $U' = U + a_0 / v$ are written with $-\frac{h/d}{uv}$ instead of
$+\frac{h/d}{uv}$ inside the second arguments of $\min\{N/v, N/u + \frac{h/d}{uv}\}$ and
$\max\{1/v, 1/u + \frac{h/d}{uv}\}$ (whereas the subsequent piecewise classification in Section 4
uses the $+\frac{h/d}{uv}$ sign). `diffUpperV_sub_diffLowerU` proves the repaired identity with
$+\frac{q}{uv}$, and `not_diffUpperV_sub_diffLowerU_paper` witnesses the failure of the
$-\frac{q}{uv}$ formula at $u = 5$, $v = 3$, $N = 10$, $q = 2$.
-/

@[expose] public section

namespace Papers.arxiv_2605_15434

open scoped BigOperators

/-! ### Shared Lattice-Point, Modular Sawtooth, and Progression Bijection Helpers -/

private lemma card_Icc_real_bounds (U V : ℝ) :
    ((Finset.Icc ⌈U⌉ ⌊V⌋).card : ℝ) =
      if U ≤ V then
        (V - U) + (@ite ℝ (∃ m : ℤ, U = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) -
          (sawtooth V - sawtooth U)
      else 0 := by
  classical
  by_cases hUV : U ≤ V
  · rw [ite_eq_left hUV]
    have hdiff :
        (V - U) + (@ite ℝ (∃ m : ℤ, U = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) -
            (sawtooth V - sawtooth U) =
          (⌊V⌋ : ℝ) - (⌊U⌋ : ℝ) +
            (@ite ℝ (∃ m : ℤ, U = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) := by
      rw [sawtooth_def V, sawtooth_def U]
      ring
    rw [hdiff]
    by_cases hm : ∃ m : ℤ, U = (m : ℝ)
    · rw [ite_eq_left hm]
      rcases hm with ⟨m, rfl⟩
      have hmV : m ≤ ⌊V⌋ := Int.le_floor.mpr hUV
      rw [Int.ceil_intCast, Int.floor_intCast, Int.card_Icc,
        ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊V⌋ + 1 - m)]
      push_cast
      ring
    · rw [ite_eq_right hm]
      have hltU : (⌊U⌋ : ℝ) < U :=
        lt_of_le_of_ne (Int.floor_le U) (fun h ↦ hm ⟨⌊U⌋, h.symm⟩)
      have hceil_eq : ⌈U⌉ = ⌊U⌋ + 1 := by
        have h1 : ⌈U⌉ ≤ ⌊U⌋ + 1 := by
          refine Int.ceil_le.mpr ?_
          exact_mod_cast (Int.lt_floor_add_one U).le
        have h2 : ⌊U⌋ < ⌈U⌉ := Int.lt_ceil.mpr hltU
        omega
      by_cases hle : ⌈U⌉ ≤ ⌊V⌋
      · rw [Int.card_Icc, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by omega : 0 ≤ ⌊V⌋ + 1 - ⌈U⌉), hceil_eq]
        push_cast
        ring
      · have hfl_eq : ⌊V⌋ = ⌊U⌋ := by
          have h1 : ⌊U⌋ ≤ ⌊V⌋ := Int.floor_mono hUV
          omega
        rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, hfl_eq]
        ring
  · rw [ite_eq_right hUV]
    have hlt : ⌊V⌋ < ⌈U⌉ := by
      exact_mod_cast (Int.floor_le V).trans_lt ((lt_of_not_ge hUV).trans_le (Int.le_ceil U))
    rw [Finset.Icc_eq_empty (not_le_of_gt hlt), Finset.card_empty, Nat.cast_zero]

private lemma sum_card_Icc_real_bounds
    (D : Finset ℕ) (U : ℕ → Finset ℕ) (V : ℕ → ℕ → Finset ℕ)
    (L R : ℕ → ℕ → ℕ → ℝ) :
    (∑ d ∈ D, ∑ u ∈ U d, ∑ v ∈ V d u,
        ((Finset.Icc ⌈L d u v⌉ ⌊R d u v⌋).card : ℝ)) =
      (∑ d ∈ D, ∑ u ∈ U d, ∑ v ∈ V d u,
          if L d u v ≤ R d u v then R d u v - L d u v else 0) +
        (∑ d ∈ D, ∑ u ∈ U d, ∑ v ∈ V d u,
          if L d u v ≤ R d u v then
            (@ite ℝ (∃ m : ℤ, L d u v = (m : ℝ)) (Classical.propDecidable _) (1 : ℝ) 0) -
              (sawtooth (R d u v) - sawtooth (L d u v))
          else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [card_Icc_real_bounds]
  split_ifs <;> ring

private lemma sawtooth_add_div_eq_of_zmod {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (x r y : ℤ)
    (hmod : (x : ZMod m) = (r : ZMod m) * (y : ZMod m)) :
    sawtooth ((c + (x : ℝ)) / (m : ℝ)) = sawtooth ((c + (r : ℝ) * (y : ℝ)) / (m : ℝ)) := by
  have hdvd : (m : ℤ) ∣ x - r * y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmod, sub_self]
  rcases hdvd with ⟨k, hk⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_real : (x : ℝ) = (r : ℝ) * (y : ℝ) + (m : ℝ) * (k : ℝ) := by
    exact_mod_cast (show x = r * y + (m : ℤ) * k by linarith [hk])
  have hdiv : (c + (x : ℝ)) / (m : ℝ) = (c + (r : ℝ) * (y : ℝ)) / (m : ℝ) + (k : ℤ) := by
    rw [hx_real]
    field_simp [hm_ne]
    ring
  rw [hdiv, sawtooth_add_intCast]

private lemma sawtooth_sub_div_eq_of_zmod {m : ℕ} (hm : 1 ≤ m) (c : ℝ) (x r y : ℤ)
    (hmod : (x : ZMod m) = -(r : ZMod m) * (y : ZMod m)) :
    sawtooth ((c - (x : ℝ)) / (m : ℝ)) = sawtooth ((c + (r : ℝ) * (y : ℝ)) / (m : ℝ)) := by
  rw [sub_eq_add_neg, ← Int.cast_neg]
  refine sawtooth_add_div_eq_of_zmod hm c (-x) r y ?_
  rw [Int.cast_neg, hmod]
  ring

private lemma gcd_decomp_of_mem_Icc {h : ℤ} {N : ℕ} (hh : 1 ≤ h)
    {x y : ℤ} (hx1 : 1 ≤ x) (hxN : x ≤ N) (hy1 : 1 ≤ y) (hyN : y ≤ N)
    (hdvd : (Nat.gcd x.natAbs y.natAbs : ℤ) ∣ h) :
    let d := Nat.gcd x.natAbs y.natAbs
    let u := x.natAbs / d
    let v := y.natAbs / d
    d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N) ∧
      u ∈ Finset.Icc 1 (N / d) ∧
      v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u) ∧
      (u : ℤ) * (d : ℤ) = x ∧
      (v : ℤ) * (d : ℤ) = y := by
  intro d u v
  have hx_pos : 0 < x.natAbs := by omega
  have hy_pos : 0 < y.natAbs := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y.natAbs hx_pos
  have hdx : d ∣ x.natAbs := Nat.gcd_dvd_left x.natAbs y.natAbs
  have hdy : d ∣ y.natAbs := Nat.gcd_dvd_right x.natAbs y.natAbs
  have hdN : d ≤ N := (Nat.le_of_dvd hx_pos hdx).trans (by omega)
  have hd_mem : d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N) := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Int.natCast_dvd.mp hdvd, by omega⟩, hd_pos, hdN⟩
  have hud : u * d = x.natAbs := Nat.div_mul_cancel hdx
  have hvd : v * d = y.natAbs := Nat.div_mul_cancel hdy
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun hu0 ↦ by simp [hu0] at hud; omega
  have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by simp [hv0] at hvd; omega
  have huN : u ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (hud ▸ (by omega : x.natAbs ≤ N))
  have hvN : v ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (hvd ▸ (by omega : y.natAbs ≤ N))
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd_pos
  have hux : (u : ℤ) * (d : ℤ) = x := by
    calc (u : ℤ) * (d : ℤ) = ((u * d : ℕ) : ℤ) := by push_cast; rfl
      _ = (x.natAbs : ℤ) := by rw [hud]
      _ = x := Int.natAbs_of_nonneg (by omega)
  have hvy : (v : ℤ) * (d : ℤ) = y := by
    calc (v : ℤ) * (d : ℤ) = ((v * d : ℕ) : ℤ) := by push_cast; rfl
      _ = (y.natAbs : ℤ) := by rw [hvd]
      _ = y := Int.natAbs_of_nonneg (by omega)
  exact ⟨hd_mem, Finset.mem_Icc.mpr ⟨hu1, huN⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, hvN⟩, hcop⟩, hux, hvy⟩

private lemma mul_gcd_params {h : ℤ} {N d u v : ℕ}
    (hd : d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N))
    (hu : u ∈ Finset.Icc 1 (N / d))
    (hv : v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u)) :
    let x : ℤ := ((u * d : ℕ) : ℤ)
    let y : ℤ := ((v * d : ℕ) : ℤ)
    1 ≤ x ∧ x ≤ N ∧ 1 ≤ y ∧ y ≤ N ∧
      Nat.gcd x.natAbs y.natAbs = d ∧
      x.natAbs / Nat.gcd x.natAbs y.natAbs = u ∧
      y.natAbs / Nat.gcd x.natAbs y.natAbs = v ∧
      (h / (d : ℤ)) * (d : ℤ) = h := by
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [Finset.mem_Icc] at hu
  rw [Finset.mem_filter, Finset.mem_Icc] at hv
  rcases hd with ⟨⟨hd_dvd, _⟩, hd1, _⟩
  rcases hu with ⟨hu1, huN⟩
  rcases hv with ⟨⟨hv1, hvN⟩, hcop⟩
  intro x y
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast Nat.mul_pos hu1 hd1
  have hy1 : 1 ≤ y := by dsimp [y]; exact_mod_cast Nat.mul_pos hv1 hd1
  have hxN : x ≤ N := by
    dsimp [x]
    exact_mod_cast (Nat.mul_le_mul_right d huN).trans (Nat.div_mul_le_self N d)
  have hyN : y ≤ N := by
    dsimp [y]
    exact_mod_cast (Nat.mul_le_mul_right d hvN).trans (Nat.div_mul_le_self N d)
  have hx_abs : x.natAbs = u * d := Int.natAbs_natCast (u * d)
  have hy_abs : y.natAbs = v * d := Int.natAbs_natCast (v * d)
  have hgcd : Nat.gcd x.natAbs y.natAbs = d := by
    rw [hx_abs, hy_abs, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  have hdiv_u : x.natAbs / Nat.gcd x.natAbs y.natAbs = u := by
    rw [hgcd, hx_abs, Nat.mul_div_cancel u hd1]
  have hdiv_v : y.natAbs / Nat.gcd x.natAbs y.natAbs = v := by
    rw [hgcd, hy_abs, Nat.mul_div_cancel v hd1]
  have hq : (h / (d : ℤ)) * (d : ℤ) = h :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr hd_dvd)
  exact ⟨hx1, hxN, hy1, hyN, hgcd, hdiv_u, hdiv_v, hq⟩

private lemma linear_param_of_eq {a b y x' h ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hx1 : 1 ≤ x') (hy1 : 1 ≤ y) (heq : a * x' + ε * (b * y) = h)
    (baseA baseB : ℕ → ℕ → ℤ → ℤ)
    (hbase : ∀ {u v : ℕ}, 1 ≤ u → Nat.Coprime u v → ∀ q : ℤ,
      baseA u v q * (u : ℤ) + ε * (baseB u v q * (v : ℤ)) = q) :
    let d := Nat.gcd x'.natAbs y.natAbs
    let u := x'.natAbs / d
    let v := y.natAbs / d
    let q := h / (d : ℤ)
    let s := (b - baseB u v q) / (u : ℤ)
    b = baseB u v q + s * (u : ℤ) ∧ a = baseA u v q - ε * s * (v : ℤ) := by
  intro d u v q s
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hd_pos
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd_pos
  have hux : (u : ℤ) * (d : ℤ) = x' := by
    calc (u : ℤ) * (d : ℤ) = ((u * d : ℕ) : ℤ) := by push_cast; rfl
      _ = (x'.natAbs : ℤ) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = x' := Int.natAbs_of_nonneg (by omega)
  have hvy : (v : ℤ) * (d : ℤ) = y := by
    calc (v : ℤ) * (d : ℤ) = ((v * d : ℕ) : ℤ) := by push_cast; rfl
      _ = (y.natAbs : ℤ) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      _ = y := Int.natAbs_of_nonneg (by omega)
  have hdd : (d : ℤ) ∣ h := by
    have hdx : (d : ℤ) ∣ x' := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdy : (d : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    rw [← heq]
    exact dvd_add (dvd_mul_of_dvd_right hdx a) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdy b) ε)
  have hau_bv : a * (u : ℤ) + ε * (b * (v : ℤ)) = q := by
    apply mul_right_cancel₀ (by exact_mod_cast hd_pos.ne' : (d : ℤ) ≠ 0)
    calc
      (a * (u : ℤ) + ε * (b * (v : ℤ))) * (d : ℤ)
        = a * ((u : ℤ) * (d : ℤ)) + ε * (b * ((v : ℤ) * (d : ℤ))) := by ring
      _ = a * x' + ε * (b * y) := by rw [hux, hvy]
      _ = h := heq
      _ = q * (d : ℤ) := (Int.ediv_mul_cancel hdd).symm
  have hbase_eq := hbase hu1 hcop q
  have hsub : (a - baseA u v q) * (u : ℤ) = (v : ℤ) * (ε * (baseB u v q - b)) := by
    linear_combination hau_bv - hbase_eq
  have hu_cop : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd_eps : (u : ℤ) ∣ ε * (baseB u v q - b) :=
    hu_cop.dvd_of_dvd_mul_left ⟨a - baseA u v q, by linarith [hsub]⟩
  have hdvd : (u : ℤ) ∣ b - baseB u v q := by
    rcases hε with rfl | rfl
    · rw [one_mul] at hdvd_eps
      exact dvd_sub_comm.mp hdvd_eps
    · convert hdvd_eps using 1
      ring
  have hb_eq : b = baseB u v q + s * (u : ℤ) := by
    have hs : s * (u : ℤ) = b - baseB u v q := Int.ediv_mul_cancel hdvd
    linarith
  have ha_eq : a = baseA u v q - ε * s * (v : ℤ) := by
    have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    apply mul_right_cancel₀ hu_ne
    calc
      a * (u : ℤ) = baseA u v q * (u : ℤ) + (v : ℤ) * (ε * (baseB u v q - b)) := by
          linarith [hsub]
      _ = (baseA u v q - ε * s * (v : ℤ)) * (u : ℤ) := by rw [hb_eq]; ring
  exact ⟨hb_eq, ha_eq⟩

private lemma zmod_natCast_mul_inv {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a : ZMod b) * (a : ZMod b)⁻¹ = 1 := by
  rcases (ZMod.isUnit_iff_coprime a b).mpr hcop with ⟨u, hu⟩
  rw [← hu]
  simp

private lemma solCount_eq_sum_card_of_param
    (h : ℤ) (N : ℕ) (hh : 1 ≤ h) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (baseA baseB : ℕ → ℕ → ℤ → ℤ)
    (hbase : ∀ {u v : ℕ}, 1 ≤ u → Nat.Coprime u v → ∀ q : ℤ,
      baseA u v q * (u : ℤ) + ε * (baseB u v q * (v : ℤ)) = q)
    (L R : ℕ → ℕ → ℕ → ℤ → ℝ)
    (hmem : ∀ {u v N' : ℕ}, 1 ≤ u → 1 ≤ v → ∀ q s : ℤ,
      s ∈ Finset.Icc ⌈L u v N' q⌉ ⌊R u v N' q⌋ ↔
        1 ≤ baseA u v q - ε * s * (v : ℤ) ∧ baseA u v q - ε * s * (v : ℤ) ≤ N' ∧
          1 ≤ baseB u v q + s * (u : ℤ) ∧ baseB u v q + s * (u : ℤ) ≤ N') :
    ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
        Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
      (fun x ↦ x.1 * x.2.2.2 + ε * (x.2.1 * x.2.2.1) = h)).card =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            (Finset.Icc ⌈L u v N (h / (d : ℤ))⌉ ⌊R u v N (h / (d : ℤ))⌋).card := by
  let I := Finset.Icc 1 (N : ℤ)
  let S := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun x ↦ x.1 * x.2.2.2 + ε * (x.2.1 * x.2.2.1) = h)
  let D := h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N)
  let U := fun d ↦ Finset.Icc 1 (N / d)
  let V := fun d u ↦ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u)
  let B := fun d u v ↦ Finset.Icc ⌈L u v N (h / (d : ℤ))⌉ ⌊R u v N (h / (d : ℤ))⌋
  let T := D.sigma fun d ↦ (U d).sigma fun u ↦ (V d u).sigma fun v ↦ B d u v
  have hcardT :
      T.card = ∑ d ∈ D, ∑ u ∈ U d, ∑ v ∈ V d u, (B d u v).card := by
    dsimp [T]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_sigma]
  rw [← hcardT]
  change S.card = T.card
  refine Finset.card_bij
    (fun x _ ↦
      let d := Nat.gcd x.2.2.2.natAbs x.2.2.1.natAbs
      let u := x.2.2.2.natAbs / d
      let v := x.2.2.1.natAbs / d
      let s := (x.2.1 - baseB u v (h / (d : ℤ))) / (u : ℤ)
      ⟨d, ⟨u, ⟨v, s⟩⟩⟩)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · dsimp only [S] at hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, ⟨hy1, hyN⟩, ⟨hx1, hxN⟩⟩, heq⟩
    set d := Nat.gcd x.2.2.2.natAbs x.2.2.1.natAbs
    have hdvd : (d : ℤ) ∣ h := by
      have hdx : (d : ℤ) ∣ x.2.2.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hdy : (d : ℤ) ∣ x.2.2.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      rw [← heq]
      exact dvd_add (dvd_mul_of_dvd_right hdx x.1)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdy x.2.1) ε)
    obtain ⟨hd_mem, hu_mem, hv_mem, _, _⟩ :=
      gcd_decomp_of_mem_Icc hh hx1 hxN hy1 hyN hdvd
    set u := x.2.2.2.natAbs / d
    set v := x.2.2.1.natAbs / d
    set q := h / (d : ℤ)
    set s := (x.2.1 - baseB u v q) / (u : ℤ)
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_mem).1
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv_mem).1).1
    obtain ⟨hb_eq, ha_eq⟩ := linear_param_of_eq hε hx1 hy1 heq baseA baseB hbase
    have hs_mem : s ∈ B d u v := by
      dsimp [B]
      rw [hmem hu1 hv1 q s, ← ha_eq, ← hb_eq]
      exact ⟨ha1, haN, hb1, hbN⟩
    exact Finset.mem_sigma.mpr ⟨hd_mem, Finset.mem_sigma.mpr ⟨hu_mem,
      Finset.mem_sigma.mpr ⟨hv_mem, hs_mem⟩⟩⟩
  · dsimp only [S] at hx₁ hx₂
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hx₁ hx₂
    rcases hx₁ with ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨hy1₁, _⟩, ⟨hx1₁, _⟩⟩, heq₁⟩
    rcases hx₂ with ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨hy1₂, _⟩, ⟨hx1₂, _⟩⟩, heq₂⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd_eq, hu_eq, hv_eq, hs_eq⟩
    have hx'_eq : x₁.2.2.2 = x₂.2.2.2 := by
      have habs : x₁.2.2.2.natAbs = x₂.2.2.2.natAbs := by
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left x₁.2.2.2.natAbs x₁.2.2.1.natAbs),
          ← Nat.div_mul_cancel (Nat.gcd_dvd_left x₂.2.2.2.natAbs x₂.2.2.1.natAbs),
          hu_eq, hd_eq]
      omega
    have hy'_eq : x₁.2.2.1 = x₂.2.2.1 := by
      have habs : x₁.2.2.1.natAbs = x₂.2.2.1.natAbs := by
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right x₁.2.2.2.natAbs x₁.2.2.1.natAbs),
          ← Nat.div_mul_cancel (Nat.gcd_dvd_right x₂.2.2.2.natAbs x₂.2.2.1.natAbs),
          hv_eq, hd_eq]
      omega
    obtain ⟨hb₁, ha₁⟩ := linear_param_of_eq hε hx1₁ hy1₁ heq₁ baseA baseB hbase
    obtain ⟨hb₂, ha₂⟩ := linear_param_of_eq hε hx1₂ hy1₂ heq₂ baseA baseB hbase
    have hb_eq : x₁.2.1 = x₂.2.1 := by
      rw [hb₁, hb₂, hs_eq, hu_eq, hv_eq, hd_eq]
    have ha_eq : x₁.1 = x₂.1 := by
      rw [ha₁, ha₂, hs_eq, hu_eq, hv_eq, hd_eq]
    rcases x₁ with ⟨a₁, b₁, y₁, x'₁⟩
    rcases x₂ with ⟨a₂, b₂, y₂, x'₂⟩
    simp only at ha_eq hb_eq hy'_eq hx'_eq
    subst ha_eq hb_eq hy'_eq hx'_eq
    rfl
  · rcases t with ⟨d, ⟨u, ⟨v, s⟩⟩⟩
    dsimp only [T] at ht
    rw [Finset.mem_sigma, Finset.mem_sigma, Finset.mem_sigma] at ht
    rcases ht with ⟨hd_mem, hu_mem, hv_mem, hs_mem⟩
    obtain ⟨hx1, hxN, hy1, hyN, hgcd, hdiv_u, hdiv_v, hq⟩ :=
      mul_gcd_params hd_mem hu_mem hv_mem
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_mem).1
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv_mem).1).1
    have hcop : Nat.Coprime u v := (Finset.mem_filter.mp hv_mem).2
    set q := h / (d : ℤ)
    let x' : ℤ := ((u * d : ℕ) : ℤ)
    let y' : ℤ := ((v * d : ℕ) : ℤ)
    set b := baseB u v q + s * (u : ℤ)
    set a := baseA u v q - ε * s * (v : ℤ)
    have hab : 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N :=
      (hmem hu1 hv1 q s).mp hs_mem
    have heq : a * x' + ε * (b * y') = h := by
      have hbase_eq := hbase hu1 hcop q
      have hx_eq : x' = (u : ℤ) * (d : ℤ) := Int.natCast_mul u d
      have hy_eq : y' = (v : ℤ) * (d : ℤ) := Int.natCast_mul v d
      rw [hx_eq, hy_eq]
      calc
        a * ((u : ℤ) * (d : ℤ)) + ε * (b * ((v : ℤ) * (d : ℤ)))
          = ((baseA u v q - ε * s * (v : ℤ)) * (u : ℤ) +
              ε * ((baseB u v q + s * (u : ℤ)) * (v : ℤ))) * (d : ℤ) := by ring
        _ = (baseA u v q * (u : ℤ) + ε * (baseB u v q * (v : ℤ))) * (d : ℤ) := by ring
        _ = q * (d : ℤ) := by rw [hbase_eq]
        _ = h := hq
    have hx_mem : (a, b, y', x') ∈ S := by
      dsimp [S]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨hab.1, hab.2.1⟩, ⟨hab.2.2.1, hab.2.2.2⟩, ⟨hy1, hyN⟩, ⟨hx1, hxN⟩⟩, heq⟩
    refine ⟨(a, b, y', x'), hx_mem, ?_⟩
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    refine ⟨hgcd, hdiv_u, hdiv_v, ?_⟩
    dsimp only [b]
    rw [hdiv_u, hdiv_v, hgcd]
    have hu_ne : (u : ℤ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    rw [add_sub_cancel_left, Int.mul_ediv_cancel s hu_ne]

/-! ### Additive-Type Arithmetic Progression Parameterization -/

/-- Canonical residue $b_0 \in \{1, \dots, u\}$ with $b_0 v \equiv q \pmod{u}$ for the
additive progression $a u + b v = q$. -/
def addBaseB (u v : ℕ) (q : ℤ) : ℤ :=
  let r := (((q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ)
  if r = 0 then (u : ℤ) else r

/-- Definitional unfolding of `addBaseB`. -/
theorem addBaseB_def (u v : ℕ) (q : ℤ) :
    addBaseB u v q =
      let r := (((q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ)
      if r = 0 then (u : ℤ) else r :=
  rfl

/-- Lower bound $1 \le b_0$ on `addBaseB` for $u \ge 1$. -/
theorem one_le_addBaseB {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) : 1 ≤ addBaseB u v q := by
  rw [addBaseB_def]
  dsimp only
  split_ifs with h
  · exact_mod_cast hu
  · have hr : 0 ≤ (((q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ) := Int.natCast_nonneg _
    omega

/-- Upper bound $b_0 \le u$ on `addBaseB` for $u \ge 1$. -/
theorem addBaseB_le {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) : addBaseB u v q ≤ u := by
  have : NeZero u := ⟨by omega⟩
  rw [addBaseB_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact_mod_cast (ZMod.val_lt ((q : ZMod u) * (v : ZMod u)⁻¹)).le

private lemma addBaseB_zmod {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    (addBaseB u v q : ZMod u) = (q : ZMod u) * (v : ZMod u)⁻¹ := by
  have : NeZero u := ⟨by omega⟩
  rw [addBaseB_def]
  dsimp only
  split_ifs with h
  · have hv0 : ((q : ZMod u) * (v : ZMod u)⁻¹).val = 0 := Int.ofNat.inj h
    have hz0 : (q : ZMod u) * (v : ZMod u)⁻¹ = 0 := by
      rw [← ZMod.natCast_zmod_val ((q : ZMod u) * (v : ZMod u)⁻¹), hv0, Nat.cast_zero]
    rw [hz0, Int.cast_natCast, ZMod.natCast_self]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Companion integer base parameter $a_0 = (q - b_0 v) / u$ for the additive progression
$a u + b v = q$. -/
def addBaseA (u v : ℕ) (q : ℤ) : ℤ :=
  (q - addBaseB u v q * (v : ℤ)) / (u : ℤ)

/-- Definitional unfolding of `addBaseA`. -/
theorem addBaseA_def (u v : ℕ) (q : ℤ) :
    addBaseA u v q = (q - addBaseB u v q * (v : ℤ)) / (u : ℤ) :=
  rfl

/-- Fundamental linear identity $a_0 u + b_0 v = q$ for coprime $u, v$ with $u \ge 1$. -/
theorem addBaseA_mul_add_addBaseB_mul {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) (q : ℤ) :
    addBaseA u v q * (u : ℤ) + addBaseB u v q * (v : ℤ) = q := by
  have hdvd : (u : ℤ) ∣ q - addBaseB u v q * (v : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [addBaseB_zmod hu q, mul_assoc, mul_comm _ (v : ZMod u),
      zmod_natCast_mul_inv hcop.symm, mul_one, sub_self]
  rw [addBaseA_def, Int.ediv_mul_cancel hdvd]
  ring

private lemma addBaseA_zmod {u v : ℕ} (hu : 1 ≤ u)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    (addBaseA u v q : ZMod v) = (q : ZMod v) * (u : ZMod v)⁻¹ := by
  have hrel := congrArg (Int.cast : ℤ → ZMod v) (addBaseA_mul_add_addBaseB_mul hu hcop q)
  push_cast at hrel
  rw [ZMod.natCast_self, mul_zero, add_zero] at hrel
  calc
    (addBaseA u v q : ZMod v)
      = (addBaseA u v q : ZMod v) * ((u : ZMod v) * (u : ZMod v)⁻¹) := by
          rw [zmod_natCast_mul_inv hcop, mul_one]
    _ = ((addBaseA u v q : ZMod v) * (u : ZMod v)) * (u : ZMod v)⁻¹ := by ring
    _ = (q : ZMod v) * (u : ZMod v)⁻¹ := by rw [hrel]

/-- Lower real progression endpoint $U = \max\{(1 - b_0) / u, (a_0 - N) / v\}$ for the
additive equation $a u + b v = q$ with $a, b \in \{1, \dots, N\}$. -/
noncomputable def addLowerU (u v N : ℕ) (q : ℤ) : ℝ :=
  max ((1 - (addBaseB u v q : ℝ)) / (u : ℝ)) (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ))

/-- Definitional unfolding of `addLowerU`. -/
theorem addLowerU_def (u v N : ℕ) (q : ℤ) :
    addLowerU u v N q =
      max ((1 - (addBaseB u v q : ℝ)) / (u : ℝ)) (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ)) :=
  rfl

/-- Upper real progression endpoint $V = \min\{(N - b_0) / u, (a_0 - 1) / v\}$ for the
additive equation $a u + b v = q$ with $a, b \in \{1, \dots, N\}$. -/
noncomputable def addUpperV (u v N : ℕ) (q : ℤ) : ℝ :=
  min (((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ)) (((addBaseA u v q : ℝ) - 1) / (v : ℝ))

/-- Definitional unfolding of `addUpperV`. -/
theorem addUpperV_def (u v N : ℕ) (q : ℤ) :
    addUpperV u v N q =
      min (((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ)) (((addBaseA u v q : ℝ) - 1) / (v : ℝ)) :=
  rfl

/-- Elimination of base parameters $(a_0, b_0)$ from the additive interval length $V - U$. -/
theorem addUpperV_sub_addLowerU {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    addUpperV u v N q - addLowerU u v N q =
      min ((N : ℝ) / (u : ℝ)) ((q : ℝ) / ((u : ℝ) * (v : ℝ)) - 1 / (v : ℝ)) -
        max (1 / (u : ℝ)) ((q : ℝ) / ((u : ℝ) * (v : ℝ)) - (N : ℝ) / (v : ℝ)) := by
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : (q : ℝ) = (addBaseA u v q : ℝ) * (u : ℝ) + (addBaseB u v q : ℝ) * (v : ℝ) := by
    exact_mod_cast (addBaseA_mul_add_addBaseB_mul hu hcop q).symm
  let c : ℝ := (addBaseB u v q : ℝ) / (u : ℝ)
  have hV : addUpperV u v N q + c =
      min ((N : ℝ) / (u : ℝ)) ((q : ℝ) / ((u : ℝ) * (v : ℝ)) - 1 / (v : ℝ)) := by
    rw [addUpperV_def, ← min_add_add_right]
    congr 1
    · dsimp [c]; field_simp [hu_ne]; ring
    · dsimp [c]; rw [hrel]; field_simp [hu_ne, hv_ne]; ring
  have hU : addLowerU u v N q + c =
      max (1 / (u : ℝ)) ((q : ℝ) / ((u : ℝ) * (v : ℝ)) - (N : ℝ) / (v : ℝ)) := by
    rw [addLowerU_def, ← max_add_add_right]
    congr 1
    · dsimp [c]; field_simp [hu_ne]; ring
    · dsimp [c]; rw [hrel]; field_simp [hu_ne, hv_ne]; ring
  linarith

/-- Modular sawtooth reduction for the first branch of `addUpperV`. -/
theorem sawtooth_addUpperV_left {u v N : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    sawtooth (((N : ℝ) - (addBaseB u v q : ℝ)) / (u : ℝ)) =
      sawtooth (((N : ℝ) + (-q : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) := by
  have : NeZero u := ⟨by omega⟩
  rw [← Int.cast_neg]
  refine sawtooth_sub_div_eq_of_zmod hu (N : ℝ) (addBaseB u v q) (-q)
    (((v : ZMod u)⁻¹).val : ℤ) ?_
  rw [addBaseB_zmod hu q, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- Modular sawtooth reduction for the second branch of `addUpperV`. -/
theorem sawtooth_addUpperV_right {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    sawtooth (((addBaseA u v q : ℝ) - 1) / (v : ℝ)) =
      sawtooth (((-1 : ℝ) + (q : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) := by
  have : NeZero v := ⟨by omega⟩
  rw [show ((addBaseA u v q : ℝ) - 1) / (v : ℝ) =
    ((-1 : ℝ) + (addBaseA u v q : ℝ)) / (v : ℝ) by ring]
  refine sawtooth_add_div_eq_of_zmod hv (-1 : ℝ) (addBaseA u v q) q
    (((u : ZMod v)⁻¹).val : ℤ) ?_
  rw [addBaseA_zmod hu hcop q, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Modular sawtooth reduction for the first branch of `addLowerU`. -/
theorem sawtooth_addLowerU_left {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    sawtooth ((1 - (addBaseB u v q : ℝ)) / (u : ℝ)) =
      sawtooth (((1 : ℝ) + (-q : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) := by
  have : NeZero u := ⟨by omega⟩
  rw [← Int.cast_neg]
  refine sawtooth_sub_div_eq_of_zmod hu (1 : ℝ) (addBaseB u v q) (-q)
    (((v : ZMod u)⁻¹).val : ℤ) ?_
  rw [addBaseB_zmod hu q, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- Modular sawtooth reduction for the second branch of `addLowerU`. -/
theorem sawtooth_addLowerU_right {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    sawtooth (((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ)) =
      sawtooth (((-(N : ℝ)) + (q : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) := by
  have : NeZero v := ⟨by omega⟩
  rw [show ((addBaseA u v q : ℝ) - (N : ℝ)) / (v : ℝ) =
    ((-(N : ℝ)) + (addBaseA u v q : ℝ)) / (v : ℝ) by ring]
  refine sawtooth_add_div_eq_of_zmod hv (-(N : ℝ)) (addBaseA u v q) q
    (((u : ZMod v)⁻¹).val : ℤ) ?_
  rw [addBaseA_zmod hu hcop q, Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Additive Main-Term and Error-Term Decomposition -/

/-- Additive main term $\mathcal{M}(h, N)$ summing $(V - U) \mathbf{1}_{V \ge U}$ over
$d \mid h$ with $1 \le d \le N$ and coprime $1 \le u, v \le N / d$. -/
noncomputable def addMainTerm (h : ℤ) (N : ℕ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
        if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
          addUpperV u v N (h / (d : ℤ)) - addLowerU u v N (h / (d : ℤ))
        else 0

/-- Definitional unfolding of `addMainTerm`. -/
theorem addMainTerm_def (h : ℤ) (N : ℕ) :
    addMainTerm h N =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
              addUpperV u v N (h / (d : ℤ)) - addLowerU u v N (h / (d : ℤ))
            else 0 :=
  rfl

/-- Additive error term $\mathcal{E}(h, N)$ summing
$(\mathbf{1}_{\mathbb{Z}}(U) - (\psi(V) - \psi(U))) \mathbf{1}_{V \ge U}$ over $d \mid h$ with
$1 \le d \le N$ and coprime $1 \le u, v \le N / d$. -/
noncomputable def addErrorTerm (h : ℤ) (N : ℕ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
        if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
          (@ite ℝ (∃ m : ℤ, addLowerU u v N (h / (d : ℤ)) = (m : ℝ))
              (Classical.propDecidable _) (1 : ℝ) 0) -
            (sawtooth (addUpperV u v N (h / (d : ℤ))) -
              sawtooth (addLowerU u v N (h / (d : ℤ))))
        else 0

/-- Definitional unfolding of `addErrorTerm`. -/
theorem addErrorTerm_def (h : ℤ) (N : ℕ) :
    addErrorTerm h N =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if addLowerU u v N (h / (d : ℤ)) ≤ addUpperV u v N (h / (d : ℤ)) then
              (@ite ℝ (∃ m : ℤ, addLowerU u v N (h / (d : ℤ)) = (m : ℝ))
                  (Classical.propDecidable _) (1 : ℝ) 0) -
                (sawtooth (addUpperV u v N (h / (d : ℤ))) -
                  sawtooth (addLowerU u v N (h / (d : ℤ))))
            else 0 :=
  rfl

private lemma mem_Icc_addLowerU_addUpperV {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (q s : ℤ) :
    s ∈ Finset.Icc ⌈addLowerU u v N q⌉ ⌊addUpperV u v N q⌋ ↔
      1 ≤ addBaseA u v q - 1 * s * (v : ℤ) ∧ addBaseA u v q - 1 * s * (v : ℤ) ≤ N ∧
        1 ≤ addBaseB u v q + s * (u : ℤ) ∧ addBaseB u v q + s * (u : ℤ) ≤ N := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, addLowerU_def, addUpperV_def,
    max_le_iff, le_min_iff, div_le_iff₀ hu_pos, div_le_iff₀ hv_pos,
    le_div_iff₀ hu_pos, le_div_iff₀ hv_pos]
  have h1 : (1 : ℤ) ≤ addBaseA u v q - 1 * s * (v : ℤ) ↔
      (s : ℝ) * (v : ℝ) ≤ (addBaseA u v q : ℝ) - 1 := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h2 : addBaseA u v q - 1 * s * (v : ℤ) ≤ (N : ℤ) ↔
      (addBaseA u v q : ℝ) - (N : ℝ) ≤ (s : ℝ) * (v : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h3 : (1 : ℤ) ≤ addBaseB u v q + s * (u : ℤ) ↔
      1 - (addBaseB u v q : ℝ) ≤ (s : ℝ) * (u : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h4 : addBaseB u v q + s * (u : ℤ) ≤ (N : ℤ) ↔
      (s : ℝ) * (u : ℝ) ≤ (N : ℝ) - (addBaseB u v q : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]
  tauto

/-- Exact main-term plus error-term decomposition for `addSolCount` when $h \ge 1$. -/
theorem addSolCount_eq_addMainTerm_add_addErrorTerm (h : ℤ) (N : ℕ) (hh : 1 ≤ h) :
    (addSolCount h N : ℝ) = addMainTerm h N + addErrorTerm h N := by
  have hbase : ∀ {u v : ℕ}, 1 ≤ u → Nat.Coprime u v → ∀ q : ℤ,
      addBaseA u v q * (u : ℤ) + 1 * (addBaseB u v q * (v : ℤ)) = q := by
    intro u v hu hcop q
    simpa using addBaseA_mul_add_addBaseB_mul hu hcop q
  have hcard := solCount_eq_sum_card_of_param h N hh 1 (Or.inl rfl)
    addBaseA addBaseB hbase addLowerU addUpperV mem_Icc_addLowerU_addUpperV
  have hsol :
      addSolCount h N =
        ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
            Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
          (fun x ↦ x.1 * x.2.2.2 + 1 * (x.2.1 * x.2.2.1) = h)).card := by
    rw [addSolCount_def]
    simp only [one_mul]
  rw [hsol, hcard, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  rw [addMainTerm_def, addErrorTerm_def]
  exact sum_card_Icc_real_bounds _ _ _ _ _

/-! ### Difference-Type Arithmetic Progression Parameterization -/

/-- Canonical residue $b_0 \in \{1, \dots, u\}$ with $b_0 v \equiv -q \pmod{u}$ for the
difference progression $a u - b v = q$. -/
def diffBaseB (u v : ℕ) (q : ℤ) : ℤ :=
  let r := (((-q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ)
  if r = 0 then (u : ℤ) else r

/-- Definitional unfolding of `diffBaseB`. -/
theorem diffBaseB_def (u v : ℕ) (q : ℤ) :
    diffBaseB u v q =
      let r := (((-q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ)
      if r = 0 then (u : ℤ) else r :=
  rfl

/-- Lower bound $1 \le b_0$ on `diffBaseB` for $u \ge 1$. -/
theorem one_le_diffBaseB {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) : 1 ≤ diffBaseB u v q := by
  rw [diffBaseB_def]
  dsimp only
  split_ifs with h
  · exact_mod_cast hu
  · have hr : 0 ≤ (((-q : ZMod u) * (v : ZMod u)⁻¹).val : ℤ) := Int.natCast_nonneg _
    omega

/-- Upper bound $b_0 \le u$ on `diffBaseB` for $u \ge 1$. -/
theorem diffBaseB_le {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) : diffBaseB u v q ≤ u := by
  have : NeZero u := ⟨by omega⟩
  rw [diffBaseB_def]
  dsimp only
  split_ifs
  · exact le_rfl
  · exact_mod_cast (ZMod.val_lt (((-q : ZMod u) * (v : ZMod u)⁻¹))).le

private lemma diffBaseB_zmod {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    (diffBaseB u v q : ZMod u) = (-q : ZMod u) * (v : ZMod u)⁻¹ := by
  have : NeZero u := ⟨by omega⟩
  rw [diffBaseB_def]
  dsimp only
  split_ifs with h
  · have hv0 : (((-q : ZMod u) * (v : ZMod u)⁻¹)).val = 0 := Int.ofNat.inj h
    have hz0 : (-q : ZMod u) * (v : ZMod u)⁻¹ = 0 := by
      rw [← ZMod.natCast_zmod_val (((-q : ZMod u) * (v : ZMod u)⁻¹)), hv0, Nat.cast_zero]
    rw [hz0, Int.cast_natCast, ZMod.natCast_self]
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Companion integer base parameter $a_0 = (q + b_0 v) / u$ for the difference progression
$a u - b v = q$. -/
def diffBaseA (u v : ℕ) (q : ℤ) : ℤ :=
  (q + diffBaseB u v q * (v : ℤ)) / (u : ℤ)

/-- Definitional unfolding of `diffBaseA`. -/
theorem diffBaseA_def (u v : ℕ) (q : ℤ) :
    diffBaseA u v q = (q + diffBaseB u v q * (v : ℤ)) / (u : ℤ) :=
  rfl

/-- Fundamental linear identity $a_0 u - b_0 v = q$ for coprime $u, v$ with $u \ge 1$. -/
theorem diffBaseA_mul_sub_diffBaseB_mul {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) (q : ℤ) :
    diffBaseA u v q * (u : ℤ) - diffBaseB u v q * (v : ℤ) = q := by
  have hdvd : (u : ℤ) ∣ q + diffBaseB u v q * (v : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [diffBaseB_zmod hu q, mul_assoc, mul_comm _ (v : ZMod u),
      zmod_natCast_mul_inv hcop.symm, mul_one, add_neg_cancel]
  rw [diffBaseA_def, Int.ediv_mul_cancel hdvd]
  ring

private lemma diffBaseA_zmod {u v : ℕ} (hu : 1 ≤ u)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    (diffBaseA u v q : ZMod v) = (q : ZMod v) * (u : ZMod v)⁻¹ := by
  have hrel := congrArg (Int.cast : ℤ → ZMod v) (diffBaseA_mul_sub_diffBaseB_mul hu hcop q)
  push_cast at hrel
  rw [ZMod.natCast_self, mul_zero, sub_zero] at hrel
  calc
    (diffBaseA u v q : ZMod v)
      = (diffBaseA u v q : ZMod v) * ((u : ZMod v) * (u : ZMod v)⁻¹) := by
          rw [zmod_natCast_mul_inv hcop, mul_one]
    _ = ((diffBaseA u v q : ZMod v) * (u : ZMod v)) * (u : ZMod v)⁻¹ := by ring
    _ = (q : ZMod v) * (u : ZMod v)⁻¹ := by rw [hrel]

/-- Lower real progression endpoint $U = \max\{(1 - a_0) / v, (1 - b_0) / u\}$ for the
difference equation $a u - b v = q$ with $a, b \in \{1, \dots, N\}$. -/
noncomputable def diffLowerU (u v _N : ℕ) (q : ℤ) : ℝ :=
  max ((1 - (diffBaseA u v q : ℝ)) / (v : ℝ)) ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ))

/-- Definitional unfolding of `diffLowerU`. -/
theorem diffLowerU_def (u v N : ℕ) (q : ℤ) :
    diffLowerU u v N q =
      max ((1 - (diffBaseA u v q : ℝ)) / (v : ℝ)) ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ)) :=
  rfl

/-- Upper real progression endpoint $V = \min\{(N - a_0) / v, (N - b_0) / u\}$ for the
difference equation $a u - b v = q$ with $a, b \in \{1, \dots, N\}$. -/
noncomputable def diffUpperV (u v N : ℕ) (q : ℤ) : ℝ :=
  min (((N : ℝ) - (diffBaseA u v q : ℝ)) / (v : ℝ)) (((N : ℝ) - (diffBaseB u v q : ℝ)) / (u : ℝ))

/-- Definitional unfolding of `diffUpperV`. -/
theorem diffUpperV_def (u v N : ℕ) (q : ℤ) :
    diffUpperV u v N q =
      min (((N : ℝ) - (diffBaseA u v q : ℝ)) / (v : ℝ))
        (((N : ℝ) - (diffBaseB u v q : ℝ)) / (u : ℝ)) :=
  rfl

/-- Repaired elimination of base parameters $(a_0, b_0)$ from the difference interval length
$V - U$, correcting the sign $-\frac{q}{uv}$ in the preprint to $+\frac{q}{uv}$. -/
theorem diffUpperV_sub_diffLowerU {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    diffUpperV u v N q - diffLowerU u v N q =
      min ((N : ℝ) / (v : ℝ)) ((N : ℝ) / (u : ℝ) + (q : ℝ) / ((u : ℝ) * (v : ℝ))) -
        max (1 / (v : ℝ)) (1 / (u : ℝ) + (q : ℝ) / ((u : ℝ) * (v : ℝ))) := by
  have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : (q : ℝ) = (diffBaseA u v q : ℝ) * (u : ℝ) - (diffBaseB u v q : ℝ) * (v : ℝ) := by
    exact_mod_cast (diffBaseA_mul_sub_diffBaseB_mul hu hcop q).symm
  let c : ℝ := (diffBaseA u v q : ℝ) / (v : ℝ)
  have hV : diffUpperV u v N q + c =
      min ((N : ℝ) / (v : ℝ)) ((N : ℝ) / (u : ℝ) + (q : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    rw [diffUpperV_def, ← min_add_add_right]
    congr 1
    · dsimp [c]; field_simp [hv_ne]; ring
    · dsimp [c]; rw [hrel]; field_simp [hu_ne, hv_ne]; ring
  have hU : diffLowerU u v N q + c =
      max (1 / (v : ℝ)) (1 / (u : ℝ) + (q : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    rw [diffLowerU_def, ← max_add_add_right]
    congr 1
    · dsimp [c]; field_simp [hv_ne]; ring
    · dsimp [c]; rw [hrel]; field_simp [hu_ne, hv_ne]; ring
  linarith

/-- Counterexample showing that the preprint's $-\frac{q}{uv}$ sign in the shifted difference
endpoints fails for $u = 5$, $v = 3$, $N = 10$, $q = 2$ (satisfying all standing bounds). -/
theorem not_diffUpperV_sub_diffLowerU_paper :
    ¬ (∀ (u v N : ℕ), 1 ≤ N → 1 ≤ u → u ≤ N → 1 ≤ v → v ≤ N → Nat.Coprime u v →
      ∀ q : ℤ, 1 ≤ q → q ≤ 2 * (N : ℤ) ^ 2 → diffLowerU u v N q ≤ diffUpperV u v N q →
        diffUpperV u v N q - diffLowerU u v N q =
          min ((N : ℝ) / (v : ℝ)) ((N : ℝ) / (u : ℝ) - (q : ℝ) / ((u : ℝ) * (v : ℝ))) -
            max (1 / (v : ℝ)) (1 / (u : ℝ) - (q : ℝ) / ((u : ℝ) * (v : ℝ)))) := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmul : ((3 : ℕ) : ZMod 5) * (2 : ZMod 5) = 1 := rfl
  have hinv : ((3 : ℕ) : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right hmul
  have hb : diffBaseB 5 3 2 = 1 := by
    rw [diffBaseB_def, hinv]
    rfl
  have ha : diffBaseA 5 3 2 = 1 := by
    rw [diffBaseA_def, hb]
    rfl
  have hle : diffLowerU 5 3 10 2 ≤ diffUpperV 5 3 10 2 := by
    rw [diffUpperV_def, diffLowerU_def, hb, ha]
    norm_num
  have hinst := h 5 3 10 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) 2 (by omega) (by norm_num) hle
  rw [diffUpperV_def, diffLowerU_def, hb, ha] at hinst
  norm_num at hinst

/-- Modular sawtooth reduction for the first branch of `diffUpperV`. -/
theorem sawtooth_diffUpperV_left {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    sawtooth (((N : ℝ) - (diffBaseA u v q : ℝ)) / (v : ℝ)) =
      sawtooth (((N : ℝ) + (-q : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) := by
  have : NeZero v := ⟨by omega⟩
  rw [← Int.cast_neg]
  refine sawtooth_sub_div_eq_of_zmod hv (N : ℝ) (diffBaseA u v q) (-q)
    (((u : ZMod v)⁻¹).val : ℤ) ?_
  rw [diffBaseA_zmod hu hcop q, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- Modular sawtooth reduction for the second branch of `diffUpperV`. -/
theorem sawtooth_diffUpperV_right {u v N : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    sawtooth (((N : ℝ) - (diffBaseB u v q : ℝ)) / (u : ℝ)) =
      sawtooth (((N : ℝ) + (q : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) := by
  have : NeZero u := ⟨by omega⟩
  refine sawtooth_sub_div_eq_of_zmod hu (N : ℝ) (diffBaseB u v q) q
    (((v : ZMod u)⁻¹).val : ℤ) ?_
  rw [diffBaseB_zmod hu q, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Modular sawtooth reduction for the first branch of `diffLowerU`. -/
theorem sawtooth_diffLowerU_left {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) (q : ℤ) :
    sawtooth ((1 - (diffBaseA u v q : ℝ)) / (v : ℝ)) =
      sawtooth (((1 : ℝ) + (-q : ℝ) * (((u : ZMod v)⁻¹).val : ℝ)) / (v : ℝ)) := by
  have : NeZero v := ⟨by omega⟩
  rw [← Int.cast_neg]
  refine sawtooth_sub_div_eq_of_zmod hv (1 : ℝ) (diffBaseA u v q) (-q)
    (((u : ZMod v)⁻¹).val : ℤ) ?_
  rw [diffBaseA_zmod hu hcop q, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- Modular sawtooth reduction for the second branch of `diffLowerU`. -/
theorem sawtooth_diffLowerU_right {u v : ℕ} (hu : 1 ≤ u) (q : ℤ) :
    sawtooth ((1 - (diffBaseB u v q : ℝ)) / (u : ℝ)) =
      sawtooth (((1 : ℝ) + (q : ℝ) * (((v : ZMod u)⁻¹).val : ℝ)) / (u : ℝ)) := by
  have : NeZero u := ⟨by omega⟩
  refine sawtooth_sub_div_eq_of_zmod hu (1 : ℝ) (diffBaseB u v q) q
    (((v : ZMod u)⁻¹).val : ℤ) ?_
  rw [diffBaseB_zmod hu q, Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Difference Main-Term and Error-Term Decomposition -/

/-- Difference main term $\mathcal{M}_-(h, N)$ summing $(V - U) \mathbf{1}_{V \ge U}$ over
$d \mid h$ with $1 \le d \le N$ and coprime $1 \le u, v \le N / d$. -/
noncomputable def diffMainTerm (h : ℤ) (N : ℕ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
        if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
          diffUpperV u v N (h / (d : ℤ)) - diffLowerU u v N (h / (d : ℤ))
        else 0

/-- Definitional unfolding of `diffMainTerm`. -/
theorem diffMainTerm_def (h : ℤ) (N : ℕ) :
    diffMainTerm h N =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
              diffUpperV u v N (h / (d : ℤ)) - diffLowerU u v N (h / (d : ℤ))
            else 0 :=
  rfl

/-- Difference error term $\mathcal{E}_-(h, N)$ summing
$(\mathbf{1}_{\mathbb{Z}}(U) - (\psi(V) - \psi(U))) \mathbf{1}_{V \ge U}$ over $d \mid h$ with
$1 \le d \le N$ and coprime $1 \le u, v \le N / d$. -/
noncomputable def diffErrorTerm (h : ℤ) (N : ℕ) : ℝ :=
  ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
        if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
          (@ite ℝ (∃ m : ℤ, diffLowerU u v N (h / (d : ℤ)) = (m : ℝ))
              (Classical.propDecidable _) (1 : ℝ) 0) -
            (sawtooth (diffUpperV u v N (h / (d : ℤ))) -
              sawtooth (diffLowerU u v N (h / (d : ℤ))))
        else 0

/-- Definitional unfolding of `diffErrorTerm`. -/
theorem diffErrorTerm_def (h : ℤ) (N : ℕ) :
    diffErrorTerm h N =
      ∑ d ∈ h.natAbs.divisors.filter (fun d ↦ 1 ≤ d ∧ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Icc 1 (N / d)).filter (Nat.Coprime u),
            if diffLowerU u v N (h / (d : ℤ)) ≤ diffUpperV u v N (h / (d : ℤ)) then
              (@ite ℝ (∃ m : ℤ, diffLowerU u v N (h / (d : ℤ)) = (m : ℝ))
                  (Classical.propDecidable _) (1 : ℝ) 0) -
                (sawtooth (diffUpperV u v N (h / (d : ℤ))) -
                  sawtooth (diffLowerU u v N (h / (d : ℤ))))
            else 0 :=
  rfl

private lemma mem_Icc_diffLowerU_diffUpperV {u v N : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (q s : ℤ) :
    s ∈ Finset.Icc ⌈diffLowerU u v N q⌉ ⌊diffUpperV u v N q⌋ ↔
      1 ≤ diffBaseA u v q - (-1) * s * (v : ℤ) ∧
        diffBaseA u v q - (-1) * s * (v : ℤ) ≤ N ∧
        1 ≤ diffBaseB u v q + s * (u : ℤ) ∧ diffBaseB u v q + s * (u : ℤ) ≤ N := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, diffLowerU_def, diffUpperV_def,
    max_le_iff, le_min_iff, div_le_iff₀ hv_pos, div_le_iff₀ hu_pos,
    le_div_iff₀ hv_pos, le_div_iff₀ hu_pos]
  have h1 : (1 : ℤ) ≤ diffBaseA u v q - (-1) * s * (v : ℤ) ↔
      1 - (diffBaseA u v q : ℝ) ≤ (s : ℝ) * (v : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h2 : diffBaseA u v q - (-1) * s * (v : ℤ) ≤ (N : ℤ) ↔
      (s : ℝ) * (v : ℝ) ≤ (N : ℝ) - (diffBaseA u v q : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h3 : (1 : ℤ) ≤ diffBaseB u v q + s * (u : ℤ) ↔
      1 - (diffBaseB u v q : ℝ) ≤ (s : ℝ) * (u : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  have h4 : diffBaseB u v q + s * (u : ℤ) ≤ (N : ℤ) ↔
      (s : ℝ) * (u : ℝ) ≤ (N : ℝ) - (diffBaseB u v q : ℝ) := by
    rw [← Int.cast_le (R := ℝ)]; push_cast; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]
  tauto

/-- Exact main-term plus error-term decomposition for `diffSolCount` when $h \ge 1$. -/
theorem diffSolCount_eq_diffMainTerm_add_diffErrorTerm (h : ℤ) (N : ℕ) (hh : 1 ≤ h) :
    (diffSolCount h N : ℝ) = diffMainTerm h N + diffErrorTerm h N := by
  have hbase : ∀ {u v : ℕ}, 1 ≤ u → Nat.Coprime u v → ∀ q : ℤ,
      diffBaseA u v q * (u : ℤ) + (-1) * (diffBaseB u v q * (v : ℤ)) = q := by
    intro u v hu hcop q
    have h1 := diffBaseA_mul_sub_diffBaseB_mul hu hcop q
    linarith
  have hcard := solCount_eq_sum_card_of_param h N hh (-1) (Or.inr rfl)
    diffBaseA diffBaseB hbase diffLowerU diffUpperV mem_Icc_diffLowerU_diffUpperV
  have hsol :
      diffSolCount h N =
        ((Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ) ×ˢ
            Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)).filter
          (fun x ↦ x.1 * x.2.2.2 + (-1) * (x.2.1 * x.2.2.1) = h)).card := by
    rw [diffSolCount_def]
    congr 1
    ext x
    simp only [Finset.mem_filter, neg_one_mul, ← sub_eq_add_neg]
  rw [hsol, hcard, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  rw [diffMainTerm_def, diffErrorTerm_def]
  exact sum_card_Icc_real_bounds _ _ _ _ _

end Papers.arxiv_2605_15434
