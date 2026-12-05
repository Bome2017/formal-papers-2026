module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maiken Gravgaard, Simon Kristensen,
   Jaroslav Hančl, "Lower bounds for the Hausdorff dimension of expressible sets",
   arXiv:2605.26839, https://arxiv.org/abs/2605.26839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.CantorGap
public import Papers.arxiv_2605_26839.Defs

/-!
# Hausdorff Dimension Bounds for Generalized Cantor Sets and Expressible Sets

Hausdorff dimension lower bounds for nested closed-interval generalized Cantor sets and
$1$-indexed expressible sets, together with a concrete generalized Cantor set of Hausdorff dimension
$0$ whose $\limsup$ gap ratio is strictly positive.

For a generalized Cantor set $C \subseteq \mathbb{R}$ with $1$-indexed branching counts $m_n \ge 2$
and positive sibling gaps $\varepsilon_n > 0$ for all $n \ge n_0$ ($n_0 \ge 1$, without requiring
$\varepsilon$ to be monotone),
$$
  \liminf_{n \to \infty}
    \frac{\log(m_1 \cdots m_n)}{-\log(m_{n + 1} \varepsilon_{n + 1})}
    \le \dim_{\mathrm{H}}(C).
$$
When the ratio converges to a limit $L \in \mathbb{R}$, $\liminf$ and $\limsup$ coincide and yield
$\mathrm{ofReal}(L) \le \dim_{\mathrm{H}}(C)$.

## Main declarations

- `ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`: general $\liminf$ Hausdorff dimension
  lower bound for `ExpressibleSet.IsGeneralizedCantorSet` with eventual branching $m_n \ge 2$ and
  non-monotone positive sibling gaps $\varepsilon_n > 0$ ($n \ge n_0$).
- `ExpressibleSet.le_dimH_of_isGeneralizedCantorSet_of_tendsto`: convergent-ratio specialization of
  `ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`.
- `ExpressibleSet.liminf_le_dimH_expressibleSet`,
  `ExpressibleSet.le_dimH_expressibleSet_of_tendsto`: turn-key Hausdorff dimension lower bounds for
  `ExpressibleSet.expressibleSet` from pairwise digit-gap estimates.
- `ExpressibleSet.exists_isGeneralizedCantorSet_dimH_zero_lt_limsup`: concrete binary generalized
  Cantor set $C \subseteq [0, 1]$ with root $[0, 1]$, strictly decreasing exact positive gaps
  $\varepsilon_n$ on $\mathbb{N}_{\ge 1}$, $\dim_{\mathrm{H}}(C) = 0$, bounded gap ratios, and
  $\limsup_{n \to \infty} \frac{\log(2^n)}{-\log(2 \varepsilon_{n + 1})} > 0$.

## Source correspondence

- Section 2 (Theorem 1, `BF`):
  `ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`,
  `ExpressibleSet.le_dimH_of_isGeneralizedCantorSet_of_tendsto`,
  `ExpressibleSet.exists_isGeneralizedCantorSet_dimH_zero_lt_limsup`.
- Section 3 (Figure 2, `fig: cantor`):
  `ExpressibleSet.liminf_le_dimH_expressibleSet`,
  `ExpressibleSet.le_dimH_expressibleSet_of_tendsto`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26839

namespace ExpressibleSet

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section GeneralizedCantorSetBound

private lemma child_mul_gap_le_two_mul_len {m' : ℕ → ℕ}
    {a' b' : ℕ → (∀ i : ℕ, Fin (m' i)) → ℝ} {ε' : ℕ → ℝ}
    (hm' : ∀ r, 2 ≤ m' r) (hle' : ∀ r η, a' r η ≤ b' r η)
    (ha_mono' : ∀ r η, a' r η ≤ a' (r + 1) η) (hb_anti' : ∀ r η, b' (r + 1) η ≤ b' r η)
    (ha_dep' : ∀ r η η', (∀ i < r, η i = η' i) → a' r η = a' r η')
    (hb_dep' : ∀ r η η', (∀ i < r, η i = η' i) → b' r η = b' r η') (hε'_pos : ∀ r, 0 < ε' r)
    (hsep' : ∀ r η η', (∀ i < r, η i = η' i) → η r ≠ η' r →
      ∀ x ∈ Set.Icc (a' (r + 1) η) (b' (r + 1) η),
      ∀ y ∈ Set.Icc (a' (r + 1) η') (b' (r + 1) η'), ε' r ≤ |x - y|)
    (η : ∀ i : ℕ, Fin (m' i)) (r : ℕ) :
    (m' r : ℝ) * ε' r ≤ 2 * (b' r η - a' r η) := by
  classical
  let upd : Fin (m' r) → (∀ i : ℕ, Fin (m' i)) := fun u ↦ Function.update η r u
  let g : Fin (m' r) → ℝ := fun u ↦ a' (r + 1) (upd u)
  have hmem_parent : ∀ u : Fin (m' r), g u ∈ Set.Icc (a' r η) (b' r η) := fun u ↦ by
    have hpre : ∀ i < r, upd u i = η i := fun i hi ↦ Function.update_of_ne hi.ne u η
    rw [← ha_dep' r (upd u) η hpre, ← hb_dep' r (upd u) η hpre]
    exact ⟨ha_mono' r (upd u), (hle' (r + 1) (upd u)).trans (hb_anti' r (upd u))⟩
  have hg_sep : ∀ u v : Fin (m' r), u ≠ v → ε' r ≤ |g u - g v| := fun u v huv ↦ by
    refine hsep' r (upd u) (upd v)
      (fun i hi ↦ (Function.update_of_ne hi.ne u η).trans (Function.update_of_ne hi.ne v η).symm)
      (by simpa [upd] using huv)
      (g u) ⟨le_rfl, hle' (r + 1) (upd u)⟩ (g v) ⟨le_rfl, hle' (r + 1) (upd v)⟩
  have hg_inj : Function.Injective g := fun u v huv ↦ by
    by_contra hne
    have h := hg_sep u v hne
    rw [huv, sub_self, abs_zero] at h
    linarith [hε'_pos r]
  let S : Finset ℝ := Finset.univ.image g
  have hS_card : S.card = m' r := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin (m' r) ↪o ℝ := S.orderEmbOfFin hS_card
  have he_mem : ∀ j : Fin (m' r), e j ∈ Set.Icc (a' r η) (b' r η) := fun j ↦ by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card j)
    exact hu ▸ hmem_parent u
  have he_sep : ∀ j₁ j₂ : Fin (m' r), j₁ ≠ j₂ → ε' r ≤ |e j₁ - e j₂| := fun j₁ j₂ hj ↦ by
    obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card j₁)
    obtain ⟨u₂, -, hu₂⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hS_card j₂)
    have hne_u : u₁ ≠ u₂ := fun h ↦ hj ( e.injective (by rw [← hu₁, ← hu₂, h]) )
    simpa only [hu₁, hu₂] using hg_sep u₁ u₂ hne_u
  let k := m' r
  have hk : 2 ≤ k := hm' r
  let h : ℕ → ℝ := fun j ↦ if hj : j < k then e ⟨j, hj⟩ else 0
  have hstep : ∀ j ∈ Finset.range (k - 1), ε' r ≤ h (j + 1) - h j := fun j hj ↦ by
    have hj_lt : j + 1 < k := by rw [Finset.mem_range] at hj; omega
    have hj0 : j < k := Nat.lt_of_succ_lt hj_lt
    have hlt_e : e ⟨j, hj0⟩ < e ⟨j + 1, hj_lt⟩ := e.strictMono (by simp)
    have hsep_e := he_sep ⟨j + 1, hj_lt⟩ ⟨j, hj0⟩ (by simp [Fin.ext_iff])
    simp only [h, hj_lt, hj0, ↓reduceDIte]
    rwa [abs_of_pos (sub_pos.mpr hlt_e)] at hsep_e
  have hsum_le : ((k - 1 : ℕ) : ℝ) * ε' r ≤ b' r η - a' r η := by
    have h1 : ∑ _j ∈ Finset.range (k - 1), ε' r ≤ ∑ j ∈ Finset.range (k - 1), (h (j + 1) - h j) :=
      Finset.sum_le_sum hstep
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub] at h1
    have hk1 : k - 1 < k := by omega
    have hk0 : 0 < k := by omega
    simp only [h, hk1, hk0, ↓reduceDIte] at h1
    linarith [(he_mem ⟨k - 1, hk1⟩).2, (he_mem ⟨0, hk0⟩).1]
  have hk_two : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast this
  nlinarith [hε'_pos r]

private lemma prod_mul_gap_le_two_mul_diam_zero_nonanti {m' : ℕ → ℕ}
    {a' b' : ℕ → (∀ i : ℕ, Fin (m' i)) → ℝ} {ε' : ℕ → ℝ}
    (hm' : ∀ r, 2 ≤ m' r) (hle' : ∀ r η, a' r η ≤ b' r η)
    (ha_mono' : ∀ r η, a' r η ≤ a' (r + 1) η) (hb_anti' : ∀ r η, b' (r + 1) η ≤ b' r η)
    (ha_dep' : ∀ r η η', (∀ i < r, η i = η' i) → a' r η = a' r η')
    (hb_dep' : ∀ r η η', (∀ i < r, η i = η' i) → b' r η = b' r η') (hε'_pos : ∀ r, 0 < ε' r)
    (hsep' : ∀ r η η', (∀ i < r, η i = η' i) → η r ≠ η' r →
      ∀ x ∈ Set.Icc (a' (r + 1) η) (b' (r + 1) η),
      ∀ y ∈ Set.Icc (a' (r + 1) η') (b' (r + 1) η'), ε' r ≤ |x - y|)
    (η₀ : ∀ i : ℕ, Fin (m' i)) (r : ℕ) :
    (∏ i ∈ Finset.range r, (m' i : ℝ)) * ((m' r : ℝ) * ε' r) ≤ 2 * (b' 0 η₀ - a' 0 η₀) := by
  classical
  let ext : (∀ j : Fin r, Fin (m' j.1)) → (∀ i : ℕ, Fin (m' i)) :=
    fun p i ↦ if hi : i < r then p ⟨i, hi⟩ else η₀ i
  have hsub0 : ∀ p : (∀ j : Fin r, Fin (m' j.1)),
      Set.Icc (a' r (ext p)) (b' r (ext p)) ⊆ Set.Icc (a' 0 η₀) (b' 0 η₀) := fun p x hx ↦ by
    have hmono : Monotone (fun t ↦ a' t (ext p)) := monotone_nat_of_le_succ fun t ↦ ha_mono' t _
    have hanti : Antitone (fun t ↦ b' t (ext p)) := antitone_nat_of_succ_le fun t ↦ hb_anti' t _
    rw [← ha_dep' 0 (ext p) η₀ (fun i hi ↦ by omega),
      ← hb_dep' 0 (ext p) η₀ (fun i hi ↦ by omega)]
    exact ⟨(hmono (Nat.zero_le r)).trans hx.1, hx.2.trans (hanti (Nat.zero_le r))⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (∀ j : Fin r, Fin (m' j.1))))
      (fun p ↦ Set.Icc (a' r (ext p)) (b' r (ext p))) := by
    intro p _ q _ hpq
    change Disjoint _ _
    rw [Set.disjoint_iff]
    rintro z ⟨hzp, hzq⟩
    have hex_fin : ∃ j : Fin r, p j ≠ q j := by
      by_contra hall
      push Not at hall
      exact hpq (funext hall)
    have hex : ∃ t < r, ext p t ≠ ext q t := by
      obtain ⟨j, hj⟩ := hex_fin
      exact ⟨j.1, j.2, by simpa only [ext, j.2, ↓reduceDIte] using hj⟩
    let t := Nat.find hex
    have ht := Nat.find_spec hex
    have hpre : ∀ i < t, ext p i = ext q i := fun i hi ↦ by
      by_contra hne
      exact Nat.find_min hex hi ⟨hi.trans ht.1, hne⟩
    have ht_le : t + 1 ≤ r := ht.1
    have hmono_p : Monotone (fun s ↦ a' s (ext p)) := monotone_nat_of_le_succ fun s ↦ ha_mono' s _
    have hanti_p : Antitone (fun s ↦ b' s (ext p)) := antitone_nat_of_succ_le fun s ↦ hb_anti' s _
    have hmono_q : Monotone (fun s ↦ a' s (ext q)) := monotone_nat_of_le_succ fun s ↦ ha_mono' s _
    have hanti_q : Antitone (fun s ↦ b' s (ext q)) := antitone_nat_of_succ_le fun s ↦ hb_anti' s _
    have hsep_z := hsep' t (ext p) (ext q) hpre ht.2
      z ⟨(hmono_p ht_le).trans hzp.1, hzp.2.trans (hanti_p ht_le)⟩
      z ⟨(hmono_q ht_le).trans hzq.1, hzq.2.trans (hanti_q ht_le)⟩
    rw [sub_self, abs_zero] at hsep_z
    linarith [hε'_pos t]
  have hvol : (∑ p : (∀ j : Fin r, Fin (m' j.1)),
        volume (Set.Icc (a' r (ext p)) (b' r (ext p)))) ≤
      volume (Set.Icc (a' 0 η₀) (b' 0 η₀)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Icc)]
    exact measure_mono (Set.iUnion₂_subset fun p _ ↦ hsub0 p)
  simp only [Real.volume_Icc] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ sub_nonneg.mpr (hle' r (ext p)))] at hvol
  have hsum_len : (∑ p : (∀ j : Fin r, Fin (m' j.1)), (b' r (ext p) - a' r (ext p))) ≤
      b' 0 η₀ - a' 0 η₀ :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hle' 0 η₀))).mp hvol
  have hcard : (Finset.univ : Finset (∀ j : Fin r, Fin (m' j.1))).card =
      ∏ i ∈ Finset.range r, m' i := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Fin.prod_univ_eq_prod_range m' r
  have hsum_gap : ∑ _p : (∀ j : Fin r, Fin (m' j.1)), (m' r : ℝ) * ε' r ≤
      ∑ p : (∀ j : Fin r, Fin (m' j.1)), 2 * (b' r (ext p) - a' r (ext p)) :=
    Finset.sum_le_sum fun p _ ↦
      child_mul_gap_le_two_mul_len hm' hle' ha_mono' hb_anti' ha_dep' hb_dep' hε'_pos hsep'
        (ext p) r
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_prod, ← Finset.mul_sum] at hsum_gap
  linarith

private lemma antitone_minorant_dimH_bound {S : Set ℝ} {m' : ℕ → ℕ}
    {a' b' : ℕ → (∀ i : ℕ, Fin (m' i)) → ℝ} {ε' : ℕ → ℝ} {s'' s' : ℝ}
    (hm' : ∀ r, 2 ≤ m' r) (hle' : ∀ r η, a' r η ≤ b' r η)
    (ha_mono' : ∀ r η, a' r η ≤ a' (r + 1) η) (hb_anti' : ∀ r η, b' (r + 1) η ≤ b' r η)
    (ha_dep' : ∀ r η η', (∀ i < r, η i = η' i) → a' r η = a' r η')
    (hb_dep' : ∀ r η η', (∀ i < r, η i = η' i) → b' r η = b' r η') (hε'_pos : ∀ r, 0 < ε' r)
    (hsep' : ∀ r η η', (∀ i < r, η i = η' i) → η r ≠ η' r →
      ∀ x ∈ Set.Icc (a' (r + 1) η) (b' (r + 1) η),
      ∀ y ∈ Set.Icc (a' (r + 1) η') (b' (r + 1) η'), ε' r ≤ |x - y|)
    (hmem' : ∀ η x, (∀ r, x ∈ Set.Icc (a' r η) (b' r η)) → x ∈ S)
    (hs''_pos : 0 < s'') (hss' : s'' < s') (hs'1 : s' ≤ 1)
    (hev : ∀ᶠ r in atTop,
      (1 : ℝ) ≤ (∏ i ∈ Finset.range r, (m' i : ℝ)) * ((m' r : ℝ) * ε' r) ^ s') :
    ENNReal.ofReal s'' ≤ dimH S := by
  classical
  have hs'_pos : 0 < s' := hs''_pos.trans hss'
  let P : ℕ → ℝ := fun r ↦ ∏ i ∈ Finset.range r, (m' i : ℝ)
  have hP_ge_two_pow : ∀ r, (2 : ℝ) ^ r ≤ P r := fun r ↦ by
    have hnat : 2 ^ r ≤ ∏ i ∈ Finset.range r, m' i := by
      simpa using Finset.prod_le_prod fun i (_ : i ∈ Finset.range r) ↦ hm' i
    dsimp only [P]
    exact_mod_cast hnat
  have hP_pos : ∀ r, 0 < P r := fun r ↦ lt_of_lt_of_le (by positivity) (hP_ge_two_pow r)
  have hm'_pos : ∀ r, (0 : ℝ) < (m' r : ℝ) := fun r ↦ by
    exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' r)
  let δ : ℕ → ℝ := fun r ↦ ((m' r : ℝ) * (P r) ^ (1 / s'))⁻¹
  have hδ_pos : ∀ r, 0 < δ r := fun r ↦
    inv_pos.mpr (mul_pos (hm'_pos r) (Real.rpow_pos_of_pos (hP_pos r) _))
  have hδ_anti : ∀ r, δ (r + 1) ≤ δ r := fun r ↦ by
    refine inv_anti₀ (mul_pos (hm'_pos r) (Real.rpow_pos_of_pos (hP_pos r) _)) ?_
    have hP_succ : P (r + 1) = P r * (m' r : ℝ) := Finset.prod_range_succ _ r
    rw [hP_succ, Real.mul_rpow (hP_pos r).le (hm'_pos r).le]
    have hexp : (1 : ℝ) ≤ 1 / s' := one_le_div hs'_pos |>.mpr hs'1
    have hm_ge1 : (1 : ℝ) ≤ (m' r : ℝ) := by exact_mod_cast (by have := hm' r; omega : 1 ≤ m' r)
    have hm1_ge1 : (1 : ℝ) ≤ (m' (r + 1) : ℝ) := by
      exact_mod_cast (by have := hm' (r + 1); omega : 1 ≤ m' (r + 1))
    have hrpow_ge : (m' r : ℝ) ≤ (m' r : ℝ) ^ (1 / s') :=
      (Real.rpow_one (m' r : ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp)
    have hmul_m : (m' r : ℝ) ≤ (m' (r + 1) : ℝ) * (m' r : ℝ) ^ (1 / s') :=
      hrpow_ge.trans (le_mul_of_one_le_left (Real.rpow_nonneg (hm'_pos r).le _) hm1_ge1)
    calc
      (m' r : ℝ) * P r ^ (1 / s') ≤ ((m' (r + 1) : ℝ) * (m' r : ℝ) ^ (1 / s')) * P r ^ (1 / s') :=
        mul_le_mul_of_nonneg_right hmul_m (Real.rpow_nonneg (hP_pos r).le _)
      _ = (m' (r + 1) : ℝ) * (P r ^ (1 / s') * (m' r : ℝ) ^ (1 / s')) := by ring
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  have hδ_le_ε' : ∀ r ≥ R₀, δ r ≤ ε' r := fun r hr ↦ by
    have h1 := hR₀ r hr
    have hme_pos : 0 < (m' r : ℝ) * ε' r := mul_pos (hm'_pos r) (hε'_pos r)
    have hrpow1 : (1 : ℝ) ≤ (P r * ((m' r : ℝ) * ε' r) ^ s') ^ (1 / s') := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 (by positivity)
    rw [Real.mul_rpow (hP_pos r).le (Real.rpow_nonneg hme_pos.le _),
      ← Real.rpow_mul hme_pos.le, mul_one_div_cancel hs'_pos.ne', Real.rpow_one] at hrpow1
    have hden_pos : 0 < (m' r : ℝ) * P r ^ (1 / s') :=
      mul_pos (hm'_pos r) (Real.rpow_pos_of_pos (hP_pos r) _)
    rw [show δ r = 1 / ((m' r : ℝ) * P r ^ (1 / s')) by rw [one_div]]
    rw [div_le_iff₀ hden_pos]
    linarith [show P r ^ (1 / s') * ((m' r : ℝ) * ε' r) = ε' r * ((m' r : ℝ) * P r ^ (1 / s'))
      by ring]
  let ratios : Finset ℝ := insert 1 ((Finset.range R₀).image fun r ↦ ε' r / δ r)
  let c : ℝ := ratios.min' (Finset.insert_nonempty _ _)
  have hc_pos : 0 < c := by
    have hmem : c ∈ ratios := Finset.min'_mem ratios (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with hc1 | hmem_img
    · linarith
    · obtain ⟨r, -, hcr⟩ := Finset.mem_image.mp hmem_img
      linarith [div_pos (hε'_pos r) (hδ_pos r)]
  have hc_le_one : c ≤ 1 := Finset.min'_le ratios 1 (Finset.mem_insert_self _ _)
  have hcδ_le : ∀ r, c * δ r ≤ ε' r := fun r ↦ by
    rcases lt_or_ge r R₀ with hlt | hge
    · have hc_le_div : c ≤ ε' r / δ r :=
        Finset.min'_le ratios _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hlt, rfl⟩))
      exact (le_div_iff₀ (hδ_pos r)).mp hc_le_div
    · calc
        c * δ r ≤ 1 * δ r := mul_le_mul_of_nonneg_right hc_le_one (hδ_pos r).le
        _ = δ r := one_mul _
        _ ≤ ε' r := hδ_le_ε' r hge
  let ε'' : ℕ → ℝ := fun r ↦ c * δ r
  refine MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps hm' hle' ha_mono' hb_anti' ha_dep'
    hb_dep' (fun r ↦ mul_pos hc_pos (hδ_pos r))
    (fun r ↦ mul_le_mul_of_nonneg_left (hδ_anti r) hc_pos.le)
    (fun r η η' hpre hne x hx y hy ↦ (hcδ_le r).trans (hsep' r η η' hpre hne x hx y hy))
    hmem' ?_
  have hexp_pos : 0 < 1 - s'' / s' := sub_pos.mpr ((div_lt_one hs'_pos).mpr hss')
  have hP_tend : Tendsto P atTop atTop :=
    tendsto_atTop_mono hP_ge_two_pow (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hrpow_tend : Tendsto (fun r ↦ c ^ s'' * (P r) ^ (1 - s'' / s')) atTop atTop :=
    Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hc_pos s'')
      ((tendsto_rpow_atTop hexp_pos).comp hP_tend)
  filter_upwards [hrpow_tend.eventually_ge_atTop 1] with r hr
  have hsimp : P r * ((m' r : ℝ) * ε'' r) ^ s'' = c ^ s'' * (P r) ^ (1 - s'' / s') := by
    have hme_eq : (m' r : ℝ) * ε'' r = c * ((P r) ^ (1 / s'))⁻¹ := by
      dsimp only [ε'', δ]
      rw [mul_inv]
      have hm_ne : (m' r : ℝ) ≠ 0 := (hm'_pos r).ne'
      field_simp [hm_ne]
    rw [hme_eq, Real.mul_rpow hc_pos.le (inv_nonneg.mpr (Real.rpow_nonneg (hP_pos r).le _)),
      Real.inv_rpow (Real.rpow_nonneg (hP_pos r).le _), ← Real.rpow_mul (hP_pos r).le,
      ← Real.rpow_neg (hP_pos r).le]
    have hmul_P : P r * (P r) ^ (-(1 / s' * s'')) = (P r) ^ (1 - s'' / s') := by
      calc
        P r * (P r) ^ (-(1 / s' * s''))
            = (P r) ^ (1 : ℝ) * (P r) ^ (-(1 / s' * s'')) := by rw [Real.rpow_one]
        _ = (P r) ^ ((1 : ℝ) + -(1 / s' * s'')) := (Real.rpow_add (hP_pos r) _ _).symm
        _ = (P r) ^ (1 - s'' / s') := by congr 1; ring
    calc
      P r * (c ^ s'' * (P r) ^ (-(1 / s' * s'')))
          = c ^ s'' * (P r * (P r) ^ (-(1 / s' * s''))) := by ring
      _ = c ^ s'' * (P r) ^ (1 - s'' / s') := by rw [hmul_P]
  rwa [hsimp]

private lemma ofReal_le_dimH_of_lt_shifted_ratio {S : Set ℝ} {m' : ℕ → ℕ}
    {a' b' : ℕ → (∀ i : ℕ, Fin (m' i)) → ℝ} {ε' : ℕ → ℝ} {s'' s' : ℝ}
    (hm' : ∀ r, 2 ≤ m' r) (hle' : ∀ r η, a' r η ≤ b' r η)
    (ha_mono' : ∀ r η, a' r η ≤ a' (r + 1) η) (hb_anti' : ∀ r η, b' (r + 1) η ≤ b' r η)
    (ha_dep' : ∀ r η η', (∀ i < r, η i = η' i) → a' r η = a' r η')
    (hb_dep' : ∀ r η η', (∀ i < r, η i = η' i) → b' r η = b' r η') (hε'_pos : ∀ r, 0 < ε' r)
    (hsep' : ∀ r η η', (∀ i < r, η i = η' i) → η r ≠ η' r →
      ∀ x ∈ Set.Icc (a' (r + 1) η) (b' (r + 1) η),
      ∀ y ∈ Set.Icc (a' (r + 1) η') (b' (r + 1) η'), ε' r ≤ |x - y|)
    (hmem' : ∀ η x, (∀ r, x ∈ Set.Icc (a' r η) (b' r η)) → x ∈ S)
    (hme_tend : Tendsto (fun r : ℕ ↦ (m' r : ℝ) * ε' r) atTop (𝓝 0))
    (hneg_log_atTop : Tendsto (fun r : ℕ ↦ -Real.log ((m' r : ℝ) * ε' r)) atTop atTop)
    (hs''_pos : 0 < s'') (hss' : s'' < s')
    (hev_ratio : ∀ᶠ r : ℕ in atTop,
      s' < Real.log (∏ i ∈ Finset.range r, (m' i : ℝ)) / (-Real.log ((m' r : ℝ) * ε' r))) :
    ENNReal.ofReal s'' ≤ dimH S := by
  let η₀ : ∀ r : ℕ, Fin (m' r) := fun r ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hm' r)⟩
  let D₀ : ℝ := 2 * (b' 0 η₀ - a' 0 η₀)
  have hev_prod : ∀ᶠ r : ℕ in atTop,
      (1 : ℝ) ≤ (∏ i ∈ Finset.range r, (m' i : ℝ)) * ((m' r : ℝ) * ε' r) ^ s' := by
    filter_upwards [hev_ratio, hneg_log_atTop.eventually_gt_atTop 0] with r hr_lt hden_pos
    have hP_pos : 0 < ∏ i ∈ Finset.range r, (m' i : ℝ) :=
      Finset.prod_pos fun i _ ↦ by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' i)
    have hme_pos : 0 < (m' r : ℝ) * ε' r :=
      mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' r)) (hε'_pos r)
    have hmul_lt := (lt_div_iff₀ hden_pos).mp hr_lt
    have hsum : 0 ≤ Real.log ((∏ i ∈ Finset.range r, (m' i : ℝ)) *
        ((m' r : ℝ) * ε' r) ^ s') := by
      rw [Real.log_mul hP_pos.ne' (Real.rpow_pos_of_pos hme_pos s').ne', Real.log_rpow hme_pos]
      linarith
    have hexp := Real.exp_le_exp.mpr hsum
    rwa [Real.exp_zero, Real.exp_log (mul_pos hP_pos (Real.rpow_pos_of_pos hme_pos s'))] at hexp
  have hs'1 : s' ≤ 1 := by
    by_contra hgt
    have hs1_pos : 0 < s' - 1 := sub_pos.mpr (not_le.mp hgt)
    have hrpow_tend : Tendsto (fun r : ℕ ↦ D₀ * ((m' r : ℝ) * ε' r) ^ (s' - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun r : ℕ ↦ ((m' r : ℝ) * ε' r) ^ (s' - 1))
          atTop (𝓝 ((0 : ℝ) ^ (s' - 1))) :=
        (Real.continuous_rpow_const hs1_pos.le).continuousAt.tendsto.comp hme_tend
      rw [Real.zero_rpow hs1_pos.ne'] at h0
      simpa only [mul_zero] using h0.const_mul D₀
    obtain ⟨r, hr1, hr_lt⟩ :=
      (hev_prod.and (hrpow_tend.eventually (gt_mem_nhds zero_lt_one))).exists
    have hme_pos : 0 < (m' r : ℝ) * ε' r :=
      mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' r)) (hε'_pos r)
    have hpack := prod_mul_gap_le_two_mul_diam_zero_nonanti hm' hle' ha_mono' hb_anti'
      ha_dep' hb_dep' hε'_pos hsep' η₀ r
    have hsplit : ((m' r : ℝ) * ε' r) ^ s' =
        ((m' r : ℝ) * ε' r) * ((m' r : ℝ) * ε' r) ^ (s' - 1) := by
      conv_lhs => rw [show s' = 1 + (s' - 1) by ring]
      rw [Real.rpow_add hme_pos, Real.rpow_one]
    have hle_D : (∏ i ∈ Finset.range r, (m' i : ℝ)) * ((m' r : ℝ) * ε' r) ^ s' ≤
        D₀ * ((m' r : ℝ) * ε' r) ^ (s' - 1) := by
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hpack (Real.rpow_nonneg hme_pos.le _)
    linarith
  exact antitone_minorant_dimH_bound hm' hle' ha_mono' hb_anti' ha_dep' hb_dep'
    hε'_pos hsep' hmem' hs''_pos hss' hs'1 hev_prod

/-- **Generalized Cantor-set Hausdorff dimension lower bound**: for any generalized Cantor set
$C \subseteq \mathbb{R}$ such that for some $n_0 \ge 1$ every level $n \ge n_0$ has branching count
$m_n \ge 2$ and positive sibling gap $\varepsilon_n > 0$ (without assuming $\varepsilon$ is
monotone),
$$
  \mathrm{ofReal}\!\left(
    \liminf_{n \to \infty}
      \frac{\log\bigl(\prod_{j = 1}^n m_j\bigr)}{-\log(m_{n + 1} \varepsilon_{n + 1})}
  \right) \le \dim_{\mathrm{H}}(C).
$$ -/
theorem liminf_le_dimH_of_isGeneralizedCantorSet {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ} {ε : ℕ → ℝ} {n₀ : ℕ}
    (hC : IsGeneralizedCantorSet C m aEnd bEnd)
    (hn₀ : 1 ≤ n₀)
    (hm : ∀ n, n₀ ≤ n → 2 ≤ m n)
    (hε_pos : ∀ n, n₀ ≤ n → 0 < ε n)
    (hsep : ∀ k, n₀ ≤ k + 1 → ∀ ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (aEnd (k + 1) ω) (bEnd (k + 1) ω),
      ∀ y ∈ Set.Icc (aEnd (k + 1) ω') (bEnd (k + 1) ω'), ε (k + 1) ≤ |x - y|) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) /
        (-Real.log ((m (n + 1) : ℝ) * ε (n + 1)))) Filter.atTop) ≤ dimH C := by
  let k₀ : ℕ := n₀ - 1
  have hk₀ : k₀ + 1 = n₀ := Nat.sub_add_cancel hn₀
  let m' : ℕ → ℕ := fun r ↦ m (n₀ + r)
  let ε' : ℕ → ℝ := fun r ↦ ε (n₀ + r)
  have hm' : ∀ r, 2 ≤ m' r := fun r ↦ hm (n₀ + r) (Nat.le_add_right n₀ r)
  have hε'_pos : ∀ r, 0 < ε' r := fun r ↦ hε_pos (n₀ + r) (Nat.le_add_right n₀ r)
  let ω₀ : ∀ j : ℕ, Fin (m (j + 1)) := fun j ↦ ⟨0, hC.hm_pos (j + 1) (Nat.le_add_left 1 j)⟩
  let embed : (∀ r : ℕ, Fin (m' r)) → (∀ j : ℕ, Fin (m (j + 1))) :=
    fun η j ↦ if hj : k₀ ≤ j then Fin.cast (congrArg m (by omega)) (η (j - k₀)) else ω₀ j
  let a' : ℕ → (∀ r : ℕ, Fin (m' r)) → ℝ := fun r η ↦ aEnd (k₀ + r) (embed η)
  let b' : ℕ → (∀ r : ℕ, Fin (m' r)) → ℝ := fun r η ↦ bEnd (k₀ + r) (embed η)
  have hle' : ∀ r η, a' r η ≤ b' r η := fun r η ↦ hC.hle (k₀ + r) (embed η)
  have ha_mono' : ∀ r η, a' r η ≤ a' (r + 1) η := fun r η ↦ by
    simpa only [a', Nat.add_assoc] using hC.ha_mono (k₀ + r) (embed η)
  have hb_anti' : ∀ r η, b' (r + 1) η ≤ b' r η := fun r η ↦ by
    simpa only [b', Nat.add_assoc] using hC.hb_anti (k₀ + r) (embed η)
  have hembed_pre : ∀ {r : ℕ} {η η' : ∀ i : ℕ, Fin (m' i)},
      (∀ i < r, η i = η' i) → ∀ j < k₀ + r, embed η j = embed η' j := fun h j hj ↦ by
    by_cases hkj : k₀ ≤ j
    · simp only [embed, hkj, ↓reduceDIte, Fin.cast_inj]
      exact h (j - k₀) (by omega)
    · simp only [embed, hkj, ↓reduceDIte]
  have ha_dep' : ∀ r η η', (∀ i < r, η i = η' i) → a' r η = a' r η' := fun r η η' h ↦
    hC.ha_dep (k₀ + r) (embed η) (embed η') (hembed_pre h)
  have hb_dep' : ∀ r η η', (∀ i < r, η i = η' i) → b' r η = b' r η' := fun r η η' h ↦
    hC.hb_dep (k₀ + r) (embed η) (embed η') (hembed_pre h)
  have hsep' : ∀ r η η', (∀ i < r, η i = η' i) → η r ≠ η' r →
      ∀ x ∈ Set.Icc (a' (r + 1) η) (b' (r + 1) η),
      ∀ y ∈ Set.Icc (a' (r + 1) η') (b' (r + 1) η'), ε' r ≤ |x - y| :=
    fun r η η' hpre hne x hx y hy ↦ by
      have hne_emb : embed η (k₀ + r) ≠ embed η' (k₀ + r) := by
        have hkj : k₀ ≤ k₀ + r := Nat.le_add_right k₀ r
        intro heq
        simp only [embed, hkj, ↓reduceDIte, Fin.cast_inj] at heq
        rw [Nat.add_sub_cancel_left] at heq
        exact hne heq
      have h := hsep (k₀ + r) (by omega) (embed η) (embed η') (hembed_pre hpre) hne_emb
        x (by simpa only [a', b', Nat.add_assoc] using hx)
        y (by simpa only [a', b', Nat.add_assoc] using hy)
      rwa [show (k₀ + r) + 1 = n₀ + r by omega] at h
  have hmem' : ∀ η x, (∀ r, x ∈ Set.Icc (a' r η) (b' r η)) → x ∈ C := fun η x hx ↦ by
    rw [hC.eq_iInter, Set.mem_iInter]
    intro k
    rw [Set.mem_iUnion]
    refine ⟨embed η, ?_⟩
    rcases le_or_gt k₀ k with hkj | hkj
    · have hr := hx (k - k₀)
      dsimp only [a', b'] at hr
      rwa [show k₀ + (k - k₀) = k by omega] at hr
    · have hmono : Monotone (fun t ↦ aEnd t (embed η)) :=
        monotone_nat_of_le_succ fun t ↦ hC.ha_mono t (embed η)
      have hanti : Antitone (fun t ↦ bEnd t (embed η)) :=
        antitone_nat_of_succ_le fun t ↦ hC.hb_anti t (embed η)
      have hr0 := hx 0
      simp only [a', b', Nat.add_zero] at hr0
      exact ⟨(hmono hkj.le).trans hr0.1, hr0.2.trans (hanti hkj.le)⟩
  let η₀ : ∀ r : ℕ, Fin (m' r) := fun r ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hm' r)⟩
  let D₀ : ℝ := 2 * (b' 0 η₀ - a' 0 η₀)
  have hme_tend : Tendsto (fun r : ℕ ↦ (m' r : ℝ) * ε' r) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun r : ℕ ↦ D₀ * ((2 : ℝ)⁻¹) ^ r)
      (fun r ↦ mul_nonneg (Nat.cast_nonneg _) (hε'_pos r).le) (fun r ↦ ?_) ?_
    · have hpack := prod_mul_gap_le_two_mul_diam_zero_nonanti hm' hle' ha_mono' hb_anti' ha_dep'
        hb_dep' hε'_pos hsep' η₀ r
      have h2pow : (2 : ℝ) ^ r ≤ ∏ i ∈ Finset.range r, (m' i : ℝ) := by
        have hnat : 2 ^ r ≤ ∏ i ∈ Finset.range r, m' i := by
          simpa using Finset.prod_le_prod fun i (_ : i ∈ Finset.range r) ↦ hm' i
        exact_mod_cast hnat
      have hmul_le : (2 : ℝ) ^ r * ((m' r : ℝ) * ε' r) ≤ D₀ :=
        (mul_le_mul_of_nonneg_right h2pow
          (mul_nonneg (Nat.cast_nonneg _) (hε'_pos r).le)).trans hpack
      calc
        (m' r : ℝ) * ε' r ≤ D₀ / (2 : ℝ) ^ r := (le_div_iff₀' (by positivity)).mpr hmul_le
        _ = D₀ * ((2 : ℝ)⁻¹) ^ r := by rw [div_eq_mul_inv, inv_pow]
    · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul D₀
  have hneg_log_atTop : Tendsto (fun r : ℕ ↦ -Real.log ((m' r : ℝ) * ε' r)) atTop atTop := by
    have hpos_ev : ∀ᶠ r in atTop, (m' r : ℝ) * ε' r ∈ Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun r ↦
        mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' r)) (hε'_pos r)
    have hnhds : Tendsto (fun r : ℕ ↦ (m' r : ℝ) * ε' r) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hme_tend, hpos_ev⟩
    exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hnhds)
  let u : ℕ → ℝ := fun n ↦
    Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) / (-Real.log ((m (n + 1) : ℝ) * ε (n + 1)))
  have hshift_liminf : Filter.liminf (fun r : ℕ ↦ u (r + k₀)) atTop = Filter.liminf u atTop := by
    change Filter.limsInf (Filter.map (u ∘ (· + k₀)) atTop) = Filter.limsInf (Filter.map u atTop)
    rw [← Filter.map_map, Filter.map_add_atTop_eq_nat k₀]
  have hu_shift_bdd : IsBoundedUnder (· ≥ ·) atTop (fun r : ℕ ↦ u (r + k₀)) := by
    refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [hneg_log_atTop.eventually_gt_atTop 0] with r hr
    have hden_eq : -Real.log ((m (r + k₀ + 1) : ℝ) * ε (r + k₀ + 1)) =
        -Real.log ((m' r : ℝ) * ε' r) := by
      dsimp only [m', ε']; rw [show r + k₀ + 1 = n₀ + r by omega]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Icc 1 (r + k₀), (m j : ℝ) := by
      have hnat : 1 ≤ ∏ j ∈ Finset.Icc 1 (r + k₀), m j :=
        Finset.one_le_prod fun j hj ↦ hC.hm_pos j (Finset.mem_Icc.mp hj).1
      exact_mod_cast hnat
    exact div_nonneg (Real.log_nonneg hprod_ge1) (hden_eq ▸ hr.le)
  set L := Filter.liminf u atTop
  rcases le_or_gt L 0 with hL | hL
  · rw [ENNReal.ofReal_of_nonpos hL]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rcases le_or_gt x 0 with hx0 | hx_pos
    · exact (nonpos_iff_eq_zero.mp hx0).le.trans zero_le
    · have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
      let s'' : ℝ := x.toReal
      have hs''_pos : 0 < s'' := ENNReal.toReal_pos hx_pos.ne' hx_ne
      have hs''_lt : s'' < L := by
        rw [← ENNReal.ofReal_toReal hx_ne] at hx; exact (ENNReal.ofReal_lt_ofReal_iff hL).mp hx
      let s' : ℝ := (s'' + L) / 2
      let s₁ : ℝ := (s' + L) / 2
      have hss' : s'' < s' := by dsimp [s']; linarith
      have hs's₁ : s' < s₁ := by dsimp [s₁, s']; linarith
      have hs₁L : s₁ < Filter.liminf (fun r : ℕ ↦ u (r + k₀)) atTop := by
        rw [hshift_liminf]; dsimp [s₁, s']; linarith
      let C₀ : ℝ := ∏ j ∈ Finset.Ico 1 n₀, (m j : ℝ)
      have hC₀_pos : 0 < C₀ := Finset.prod_pos fun j hj ↦ by
        exact_mod_cast hC.hm_pos j (Finset.mem_Ico.mp hj).1
      have hconst_tend : Tendsto (fun r : ℕ ↦ Real.log C₀ / (-Real.log ((m' r : ℝ) * ε' r)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hneg_log_atTop
      have hev_ratio : ∀ᶠ r : ℕ in atTop,
          s' < Real.log (∏ i ∈ Finset.range r, (m' i : ℝ)) /
            (-Real.log ((m' r : ℝ) * ε' r)) := by
        filter_upwards [eventually_lt_of_lt_liminf hs₁L hu_shift_bdd,
          hconst_tend.eventually (gt_mem_nhds (sub_pos.mpr hs's₁)),
          hneg_log_atTop.eventually_gt_atTop 0] with r hu_r hconst_r _
        have hprod_split : ∏ j ∈ Finset.Icc 1 (r + k₀), (m j : ℝ) =
            C₀ * ∏ i ∈ Finset.range r, (m' i : ℝ) := by
          have hIco : Finset.Icc 1 (r + k₀) = Finset.Ico 1 (n₀ + r) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIco, ← Finset.prod_Ico_consecutive _ hn₀ (Nat.le_add_right n₀ r)]
          congr 1
          rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
        have hP_pos : 0 < ∏ i ∈ Finset.range r, (m' i : ℝ) :=
          Finset.prod_pos fun i _ ↦ by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm' i)
        have hur_eq : u (r + k₀) =
            Real.log C₀ / (-Real.log ((m' r : ℝ) * ε' r)) +
              Real.log (∏ i ∈ Finset.range r, (m' i : ℝ)) /
                (-Real.log ((m' r : ℝ) * ε' r)) := by
          dsimp only [u, m', ε']
          rw [show r + k₀ + 1 = n₀ + r by omega, hprod_split,
            Real.log_mul hC₀_pos.ne' hP_pos.ne', add_div]
        linarith
      have hdim := ofReal_le_dimH_of_lt_shifted_ratio hm' hle' ha_mono' hb_anti' ha_dep' hb_dep'
        hε'_pos hsep' hmem' hme_tend hneg_log_atTop hs''_pos hss' hev_ratio
      rwa [ENNReal.ofReal_toReal hx_ne] at hdim

/-- **Convergent-limit Hausdorff dimension lower bound** for a generalized Cantor set $C$: if the
gap ratio $\frac{\log(m_1 \cdots m_n)}{-\log(m_{n + 1} \varepsilon_{n + 1})}$ converges to $L$, then
$\mathrm{ofReal}(L) \le \dim_{\mathrm{H}}(C)$. -/
theorem le_dimH_of_isGeneralizedCantorSet_of_tendsto {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ} {ε : ℕ → ℝ} {n₀ : ℕ} {L : ℝ}
    (hC : IsGeneralizedCantorSet C m aEnd bEnd) (hn₀ : 1 ≤ n₀) (hm : ∀ n, n₀ ≤ n → 2 ≤ m n)
    (hε_pos : ∀ n, n₀ ≤ n → 0 < ε n)
    (hsep : ∀ k, n₀ ≤ k + 1 → ∀ ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (aEnd (k + 1) ω) (bEnd (k + 1) ω),
      ∀ y ∈ Set.Icc (aEnd (k + 1) ω') (bEnd (k + 1) ω'), ε (k + 1) ≤ |x - y|)
    (hL : Tendsto (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) /
        (-Real.log ((m (n + 1) : ℝ) * ε (n + 1)))) atTop (𝓝 L)) :
    ENNReal.ofReal L ≤ dimH C := by
  rw [← hL.liminf_eq]
  exact liminf_le_dimH_of_isGeneralizedCantorSet hC hn₀ hm hε_pos hsep

/-- **Expressible-set Hausdorff dimension lower bound ($\liminf$ form)**: combining the digit
Cantor-tree representation `ExpressibleSet.isGeneralizedCantorSet_expressibleSet` with
`ExpressibleSet.liminf_le_dimH_of_isGeneralizedCantorSet`. -/
theorem liminf_le_dimH_expressibleSet {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    {ε : ℕ → ℝ} {n₀ : ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n) (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty) (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n) (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    (hn₀ : 1 ≤ n₀) (hm : ∀ n, n₀ ≤ n → 2 ≤ m n) (hε_pos : ∀ n, n₀ ≤ n → 0 < ε n)
    (hgap : ∀ n, n₀ ≤ n → ∀ u ∈ D n, ∀ v ∈ D n, u < v →
      ε n ≤ (1 / ((u : ℝ) * a n) - 1 / ((v : ℝ) * a n)) -
        ∑' i : ℕ, (1 / (↑(sInf (D (n + 1 + i))) * a (n + 1 + i)) -
          1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i)))) :
    ENNReal.ofReal (Filter.liminf (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) /
        (-Real.log ((m (n + 1) : ℝ) * ε (n + 1)))) Filter.atTop) ≤
      dimH (expressibleSet a D) := by
  refine liminf_le_dimH_of_isGeneralizedCantorSet
    (isGeneralizedCantorSet_expressibleSet ha_pos hfin hne hD_pos hcard hsumm)
    hn₀ hm hε_pos fun k hk ω ω' hpre hne_ω x hx y hy ↦ ?_
  refine le_abs_sub_of_mem_expressibleCantor_Icc ha_pos hfin hne hD_pos hcard hsumm
    (fun u hu v hv huv ↦ ?_) hpre hne_ω hx hy
  have h := hgap (k + 1) hk u hu v hv huv
  have hts : (∑' i : ℕ, (1 / (↑(sInf (D (k + 1 + 1 + i))) * a (k + 1 + 1 + i)) -
        1 / (↑(sSup (D (k + 1 + 1 + i))) * a (k + 1 + 1 + i)))) =
      ∑' i : ℕ, (1 / (↑(sInf (D (k + 2 + i))) * a (k + 2 + i)) -
        1 / (↑(sSup (D (k + 2 + i))) * a (k + 2 + i))) :=
    tsum_congr fun i ↦ by rw [show k + 1 + 1 + i = k + 2 + i by omega]
  rwa [hts] at h

/-- **Expressible-set Hausdorff dimension lower bound (convergent-limit form)**: when the gap ratio
converges to $L$, $\mathrm{ofReal}(L) \le \dim_{\mathrm{H}}(\mathcal{K}(A, (D_n)_{n = 1}^\infty))$.
-/
theorem le_dimH_expressibleSet_of_tendsto {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    {ε : ℕ → ℝ} {n₀ : ℕ} {L : ℝ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n) (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty) (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n) (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    (hn₀ : 1 ≤ n₀) (hm : ∀ n, n₀ ≤ n → 2 ≤ m n) (hε_pos : ∀ n, n₀ ≤ n → 0 < ε n)
    (hgap : ∀ n, n₀ ≤ n → ∀ u ∈ D n, ∀ v ∈ D n, u < v →
      ε n ≤ (1 / ((u : ℝ) * a n) - 1 / ((v : ℝ) * a n)) -
        ∑' i : ℕ, (1 / (↑(sInf (D (n + 1 + i))) * a (n + 1 + i)) -
          1 / (↑(sSup (D (n + 1 + i))) * a (n + 1 + i))))
    (hL : Tendsto (fun n : ℕ ↦
      Real.log (∏ j ∈ Finset.Icc 1 n, (m j : ℝ)) /
        (-Real.log ((m (n + 1) : ℝ) * ε (n + 1)))) atTop (𝓝 L)) :
    ENNReal.ofReal L ≤ dimH (expressibleSet a D) := by
  rw [← hL.liminf_eq]
  exact liminf_le_dimH_expressibleSet ha_pos hfin hne hD_pos hcard hsumm hn₀ hm hε_pos hgap

end GeneralizedCantorSetBound

section LimsupCounterexample

private def cliffIndex : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 * cliffIndex k + (cliffIndex k + 1) ^ 2 + 2

private lemma cliffIndex_strictMono : StrictMono cliffIndex :=
  strictMono_nat_of_lt_succ fun k ↦ by
    change cliffIndex k < 4 * cliffIndex k + (cliffIndex k + 1) ^ 2 + 2
    nlinarith

private lemma one_le_cliffIndex (k : ℕ) : 1 ≤ cliffIndex k :=
  (show 1 = cliffIndex 0 from rfl).trans_le (cliffIndex_strictMono.monotone (Nat.zero_le k))

private lemma zero_not_mem_range_cliffIndex : 0 ∉ Set.range cliffIndex := by
  rintro ⟨k, hk⟩
  linarith [one_le_cliffIndex k]

private noncomputable def cliffLen : ℕ → ℝ
  | 0 => 1
  | n + 1 => by
    classical
    exact if n ∈ Set.range cliffIndex then
      (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ ((n + 1) ^ 2) * cliffLen n
    else (1 / 3 : ℝ) * cliffLen n

private lemma cliffLen_succ_of_mem {n : ℕ} (h : n ∈ Set.range cliffIndex) :
    cliffLen (n + 1) = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ ((n + 1) ^ 2) * cliffLen n := by
  simp only [cliffLen]; split_ifs; rfl

private lemma cliffLen_succ_of_not_mem {n : ℕ} (h : n ∉ Set.range cliffIndex) :
    cliffLen (n + 1) = (1 / 3 : ℝ) * cliffLen n := by
  simp only [cliffLen]; split_ifs; rfl

private lemma cliffLen_pos (n : ℕ) : 0 < cliffLen n := by
  induction n with
  | zero => exact zero_lt_one
  | succ m ih => simp only [cliffLen]; split_ifs <;> positivity

private lemma cliffLen_succ_le_third (n : ℕ) : cliffLen (n + 1) ≤ (1 / 3 : ℝ) * cliffLen n := by
  simp only [cliffLen]; split_ifs
  · have hpow_le : ((2 : ℝ)⁻¹) ^ ((n + 1) ^ 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (cliffLen_pos n).le
  · exact le_rfl

private lemma cliffLen_le_third_pow (n : ℕ) : cliffLen n ≤ ((1 / 3 : ℝ)) ^ n := by
  induction n with
  | zero => simp [cliffLen]
  | succ m ih =>
    calc cliffLen (m + 1) ≤ (1 / 3 : ℝ) * cliffLen m := cliffLen_succ_le_third m
      _ ≤ (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by gcongr
      _ = (1 / 3 : ℝ) ^ (m + 1) := by ring

private lemma inv_two_pow_four_mul_le_cliffLen (k : ℕ) :
    ((2 : ℝ)⁻¹) ^ (4 * cliffIndex k) ≤ cliffLen (cliffIndex k) := by
  induction k with
  | zero =>
    have h1 : cliffLen 1 = 1 / 3 := by
      rw [cliffLen_succ_of_not_mem zero_not_mem_range_cliffIndex]; simp [cliffLen]
    change ((2 : ℝ)⁻¹) ^ 4 ≤ cliffLen 1; rw [h1]; norm_num
  | succ k ih =>
    have hmem : cliffIndex k ∈ Set.range cliffIndex := ⟨k, rfl⟩
    have hstep_cliff : ((2 : ℝ)⁻¹) ^ (cliffIndex (k + 1)) ≤ cliffLen (cliffIndex k + 1) := by
      have hexp : cliffIndex (k + 1) = 2 + (cliffIndex k + 1) ^ 2 + 4 * cliffIndex k := by
        change 4 * cliffIndex k + (cliffIndex k + 1) ^ 2 + 2 = _; ring
      rw [cliffLen_succ_of_mem hmem, show (1 / 4 : ℝ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num,
        hexp, pow_add, pow_add]
      gcongr
    have hwalk : ∀ t : ℕ, cliffIndex k + 1 + t ≤ cliffIndex (k + 1) →
        ((2 : ℝ)⁻¹) ^ (cliffIndex (k + 1) + 2 * t) ≤ cliffLen (cliffIndex k + 1 + t) := by
      intro t
      induction t with
      | zero => intro _; simpa using hstep_cliff
      | succ t iht =>
        intro hlt
        have hnot_mem : cliffIndex k + 1 + t ∉ Set.range cliffIndex := by
          rintro ⟨j, hj⟩
          have hkj : k < j := cliffIndex_strictMono.lt_iff_lt.mp (by omega)
          have hjk1 : j < k + 1 := cliffIndex_strictMono.lt_iff_lt.mp (by omega)
          omega
        have hprev := iht (by omega)
        rw [show cliffIndex k + 1 + (t + 1) = (cliffIndex k + 1 + t) + 1 by omega,
          cliffLen_succ_of_not_mem hnot_mem]
        calc ((2 : ℝ)⁻¹) ^ (cliffIndex (k + 1) + 2 * (t + 1))
            = ((2 : ℝ)⁻¹) ^ 2 * ((2 : ℝ)⁻¹) ^ (cliffIndex (k + 1) + 2 * t) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (1 / 3 : ℝ) * cliffLen (cliffIndex k + 1 + t) :=
            mul_le_mul (by norm_num) hprev (by positivity) (by norm_num)
    have hle_next := Nat.succ_le_of_lt (cliffIndex_strictMono (Nat.lt_add_one k))
    have hend := hwalk (cliffIndex (k + 1) - (cliffIndex k + 1)) (by omega)
    rw [show cliffIndex k + 1 + (cliffIndex (k + 1) - (cliffIndex k + 1)) = cliffIndex (k + 1)
      by omega] at hend
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans hend

private noncomputable def cliffGap : ℕ → ℝ
  | 0 => 1
  | m + 1 => cliffLen m - 2 * cliffLen (m + 1)

private lemma third_mul_cliffLen_le_cliffGap (m : ℕ) :
    (1 / 3 : ℝ) * cliffLen m ≤ cliffGap (m + 1) := by
  change (1 / 3 : ℝ) * cliffLen m ≤ cliffLen m - 2 * cliffLen (m + 1)
  linarith [cliffLen_succ_le_third m]

private lemma cliffGap_lt_cliffLen (m : ℕ) : cliffGap (m + 1) < cliffLen m := by
  change cliffLen m - 2 * cliffLen (m + 1) < cliffLen m
  linarith [cliffLen_pos (m + 1)]

private noncomputable def cliffLeft : ℕ → (ℕ → Fin 2) → ℝ
  | 0, _ => 0
  | k + 1, ω => cliffLeft k ω + if (ω k).1 = 0 then 0 else cliffLen k - cliffLen (k + 1)

private noncomputable def cliffRight (k : ℕ) (ω : ℕ → Fin 2) : ℝ := cliffLeft k ω + cliffLen k

private lemma cliffLeft_congr : ∀ k (ω ω' : ℕ → Fin 2),
    (∀ j < k, ω j = ω' j) → cliffLeft k ω = cliffLeft k ω'
  | 0, _, _, _ => rfl
  | k + 1, ω, ω', h => by
    simp only [cliffLeft, cliffLeft_congr k ω ω' (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h k (Nat.lt_succ_self k)]

private lemma two_pow_succ_le_three_pow {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n + 1) ≤ (3 : ℝ) ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => norm_num
  | succ d ih =>
    have ih' := ih (Nat.le_add_right 2 d)
    calc
      (2 : ℝ) ^ (2 + (d + 1) + 1) = 2 * (2 : ℝ) ^ (2 + d + 1) := by ring
      _ ≤ 3 * (3 : ℝ) ^ (2 + d) := mul_le_mul (by norm_num) ih' (by positivity) (by norm_num)
      _ = (3 : ℝ) ^ (2 + (d + 1)) := by ring

private lemma cliffCantor_dimH_eq_zero :
    dimH (⋂ k : ℕ, ⋃ ω : ℕ → Fin 2, Set.Icc (cliffLeft k ω) (cliffRight k ω)) = 0 := by
  let C : Set ℝ := ⋂ k : ℕ, ⋃ ω : ℕ → Fin 2, Set.Icc (cliffLeft k ω) (cliffRight k ω)
  have hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → cliffRight k ω = cliffRight k ω' :=
    fun k ω ω' h ↦ by dsimp [cliffRight]; rw [cliffLeft_congr k ω ω' h]
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt fun y hy ↦ ?_)
  rcases eq_top_or_lt_top y with rfl | hy_top
  · exact (Dynamics.dimH_le_one C).trans_lt ENNReal.one_lt_top
  · have hd_pos : 0 < y.toReal := ENNReal.toReal_pos hy.ne' hy_top.ne
    let d : ℝ := y.toReal / 2
    have hd : 0 < d := half_pos hd_pos
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / d)
    let M : ℕ → ℕ := fun k ↦ cliffIndex (k + K₀) + 1
    let ι : ℕ → Type := fun k ↦ Fin (M k) → Fin 2
    let ext_k : ∀ k, ι k → (ℕ → Fin 2) :=
      fun k p j ↦ if hj : j < M k then p ⟨j, hj⟩ else 0
    let t : ∀ k, ι k → Set ℝ :=
      fun k p ↦ Set.Icc (cliffLeft (M k) (ext_k k p)) (cliffRight (M k) (ext_k k p))
    let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (cliffLen (M k))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hlen_tend : Tendsto (fun k ↦ cliffLen (M k)) atTop (𝓝 0) := by
        refine squeeze_zero (fun k ↦ (cliffLen_pos (M k)).le)
          (fun k ↦ (cliffLen_le_third_pow (M k)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
              have h1 : k + K₀ ≤ cliffIndex (k + K₀) := cliffIndex_strictMono.id_le (k + K₀)
              change k ≤ cliffIndex (k + K₀) + 1; omega)))
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlen_tend
      rwa [ENNReal.ofReal_zero] at hcomp
    have ht_ediam : ∀ k p, Metric.ediam (t k p) = r k := fun k p ↦ by
      dsimp only [t, r, cliffRight]; rw [Real.ediam_Icc]; ring_nf
    have hcov : ∀ k, C ⊆ ⋃ p : ι k, t k p := fun k x hx ↦ by
      obtain ⟨ω, hω⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx (M k))
      let p : ι k := fun j ↦ ω j.1
      have hpre : ∀ j < M k, ext_k k p j = ω j := fun j hj ↦ by simp [ext_k, p, hj]
      refine Set.mem_iUnion.mpr ⟨p, ?_⟩
      dsimp only [t]
      rwa [cliffLeft_congr (M k) (ext_k k p) ω hpre, hb_dep (M k) (ext_k k p) ω hpre]
    have hsum : ∀ k, (∑' p : ι k, Metric.ediam (t k p) ^ d) ≤ 1 := fun k ↦ by
      rw [tsum_fintype]; simp_rw [ht_ediam]; rw [Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (ι k) = 2 ^ M k := by dsimp [ι]; simp
      dsimp only [r]
      rw [hcard, nsmul_eq_mul, ENNReal.ofReal_rpow_of_pos (cliffLen_pos (M k))]
      have hcast : ((2 ^ M k : ℕ) : ℝ≥0∞) * ENNReal.ofReal (cliffLen (M k) ^ d) =
          ENNReal.ofReal ((2 : ℝ) ^ M k * cliffLen (M k) ^ d) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcliff_len : cliffLen (M k) ≤ ((2 : ℝ)⁻¹) ^ (M k ^ 2) := by
        dsimp only [M]; rw [cliffLen_succ_of_mem ⟨k + K₀, rfl⟩]
        have hl_le1 := (cliffLen_le_third_pow (cliffIndex (k + K₀))).trans
          (pow_le_one₀ (by norm_num) (by norm_num))
        calc (1 / 4 : ℝ) * ((2 : ℝ)⁻¹) ^ ((cliffIndex (k + K₀) + 1) ^ 2) *
              cliffLen (cliffIndex (k + K₀))
            ≤ 1 * ((2 : ℝ)⁻¹) ^ ((cliffIndex (k + K₀) + 1) ^ 2) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                hl_le1 (cliffLen_pos _).le (by positivity)
          _ = ((2 : ℝ)⁻¹) ^ ((cliffIndex (k + K₀) + 1) ^ 2) := by ring
      have hrpow_le := Real.rpow_le_rpow (cliffLen_pos (M k)).le hcliff_len hd.le
      have hpow_rpow : (2 : ℝ) ^ M k * (((2 : ℝ)⁻¹) ^ (M k ^ 2)) ^ d =
          (2 : ℝ) ^ ((M k : ℝ) * (1 - d * (M k : ℝ))) := by
        rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (M k ^ 2),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (M k), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      have hMk_ge : (1 / d) ≤ (M k : ℝ) := by
        have hnat : K₀ ≤ M k := by
          have h1 : k + K₀ ≤ cliffIndex (k + K₀) := cliffIndex_strictMono.id_le (k + K₀)
          change K₀ ≤ cliffIndex (k + K₀) + 1; omega
        exact hK₀.le.trans (by exact_mod_cast hnat)
      have hexp_nonpos : (M k : ℝ) * (1 - d * (M k : ℝ)) ≤ 0 := by
        have hdm : 1 ≤ d * (M k : ℝ) := (div_le_iff₀' hd).mp hMk_ge
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      calc (2 : ℝ) ^ M k * cliffLen (M k) ^ d
          ≤ (2 : ℝ) ^ M k * (((2 : ℝ)⁻¹) ^ (M k ^ 2)) ^ d := by gcongr
        _ = (2 : ℝ) ^ ((M k : ℝ) * (1 - d * (M k : ℝ))) := hpow_rpow
        _ ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_nonpos
        _ = 1 := Real.rpow_zero 2
    have hdim_le := Dynamics.dimH_le_of_forall_ediam_le_tsum hd.le hr_tend t ENNReal.one_ne_top
      (fun k p ↦ (ht_ediam k p).le) hcov hsum
    rw [← ENNReal.ofReal_toReal hy_top.ne]
    exact hdim_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr (half_lt_self hd_pos))

private lemma cliffGap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cliffGap n := by
  rcases n with _ | m
  · omega
  · exact lt_of_lt_of_le (by positivity [cliffLen_pos m]) (third_mul_cliffLen_le_cliffGap m)

private lemma cliffRatio_bdd_and_limsup_pos :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
      Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) / (-Real.log (2 * cliffGap (n + 1)))) ∧
    0 < Filter.limsup (fun n : ℕ ↦
      Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) / (-Real.log (2 * cliffGap (n + 1))))
      Filter.atTop := by
  let R : ℕ → ℝ := fun n ↦
    Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) / (-Real.log (2 * cliffGap (n + 1)))
  have htwo_gap_le : ∀ n ≥ 2, 2 * cliffGap (n + 1) ≤ ((2 : ℝ)⁻¹) ^ n := fun n hn ↦ by
    have h1 := (cliffGap_lt_cliffLen n).le.trans (cliffLen_le_third_pow n)
    refine (by linarith : 2 * cliffGap (n + 1) ≤ 2 * (1 / 3 : ℝ) ^ n).trans ?_
    calc 2 * (1 / 3 : ℝ) ^ n = 2 / (3 : ℝ) ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ 1 / (2 : ℝ) ^ n := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [show (2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) by ring,
          two_pow_succ_le_three_pow hn]
      _ = ((2 : ℝ)⁻¹) ^ n := by rw [one_div, inv_pow]
  have hR_le_one : ∀ n ≥ 2, R n ≤ 1 := fun n hn ↦ by
    have hgap_pos := mul_pos (by norm_num : (0 : ℝ) < 2) (cliffGap_pos (Nat.le_add_left 1 n))
    have hlog_le : Real.log (2 * cliffGap (n + 1)) ≤ -(n : ℝ) * Real.log 2 :=
      (Real.log_le_log hgap_pos (htwo_gap_le n hn)).trans_eq
        (by rw [Real.log_pow, Real.log_inv]; ring)
    have hnum_eq : Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) = (n : ℝ) * Real.log 2 := by
      rw [Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega, Real.log_pow]
    have hnum_pos : 0 < (n : ℝ) * Real.log 2 :=
      mul_pos (by exact_mod_cast (by omega : 0 < n)) (Real.log_pos (by norm_num))
    dsimp only [R]; rw [hnum_eq, div_le_one (by linarith)]; linarith
  have hR_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop R := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn using hR_le_one n hn
  have hR_cliff : ∀ k ≥ 1, (1 / 5 : ℝ) ≤ R (cliffIndex k) := fun k hk ↦ by
    let n := cliffIndex k
    have hn_ge2 : 2 ≤ n := by
      have hlt := cliffIndex_strictMono (show 0 < k by omega); change 1 < n at hlt; omega
    have h2gap_pos := mul_pos zero_lt_two (cliffGap_pos (Nat.le_add_left 1 n))
    have hgap_ge : ((2 : ℝ)⁻¹) ^ (5 * n) ≤ 2 * cliffGap (n + 1) := by
      have h1 : (2 : ℝ) * ((1 / 4 : ℝ) * cliffLen n) ≤ 2 * cliffGap (n + 1) := by
        linarith [third_mul_cliffLen_le_cliffGap n, cliffLen_pos n]
      have h2 : ((2 : ℝ)⁻¹) ^ (4 * n + 1) ≤ (2 : ℝ) * ((1 / 4 : ℝ) * cliffLen n) := by
        calc ((2 : ℝ)⁻¹) ^ (4 * n + 1) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ (4 * n) := pow_succ' _ _
          _ ≤ (2 : ℝ)⁻¹ * cliffLen n := by gcongr; exact inv_two_pow_four_mul_le_cliffLen k
          _ = (2 : ℝ) * ((1 / 4 : ℝ) * cliffLen n) := by ring
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 * n + 1 ≤ 5 * n)).trans
        (h2.trans h1)
    have hgap_lt1 := (htwo_gap_le n hn_ge2).trans_lt
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have hden_pos := neg_pos.mpr (Real.log_neg h2gap_pos hgap_lt1)
    have hden_le : -Real.log (2 * cliffGap (n + 1)) ≤ 5 * (n : ℝ) * Real.log 2 := by
      have hlog_ge := Real.log_le_log (by positivity) hgap_ge
      rw [Real.log_pow, Real.log_inv] at hlog_ge; push_cast at hlog_ge; linarith
    have hnum_eq : Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) = (n : ℝ) * Real.log 2 := by
      rw [Finset.prod_const, Nat.card_Icc, show n + 1 - 1 = n by omega, Real.log_pow]
    dsimp only [R]; rw [hnum_eq, le_div_iff₀ hden_pos]
    calc (1 / 5 : ℝ) * (-Real.log (2 * cliffGap (n + 1)))
        ≤ (1 / 5 : ℝ) * (5 * (n : ℝ) * Real.log 2) := by gcongr
      _ = (n : ℝ) * Real.log 2 := by ring
  have hfreq : ∃ᶠ n in atTop, (1 / 5 : ℝ) ≤ R n := Filter.frequently_atTop.mpr fun M ↦
    ⟨cliffIndex (max 1 M), (le_max_right 1 M).trans (cliffIndex_strictMono.id_le _),
      hR_cliff (max 1 M) (le_max_left 1 M)⟩
  exact ⟨hR_bdd, lt_of_lt_of_le (by norm_num) (Filter.le_limsup_of_frequently_le hfreq hR_bdd)⟩

/-- **Refutation of $\limsup$ in the Cantor-set dimension formula**: there exists a concrete binary
generalized Cantor set $C \subseteq [0, 1]$ with root $[0, 1]$, strictly decreasing exact positive
sibling gaps $\varepsilon_n$ on $\mathbb{N}_{\ge 1}$, Hausdorff dimension $\dim_{\mathrm{H}}(C) = 0$
and bounded gap ratios satisfying
$$
  0 < \limsup_{n \to \infty}
    \frac{\log\bigl(\prod_{j = 1}^n 2\bigr)}{-\log(2 \varepsilon_{n + 1})}.
$$ -/
theorem exists_isGeneralizedCantorSet_dimH_zero_lt_limsup :
    ∃ (C : Set ℝ) (aEnd bEnd : ℕ → (ℕ → Fin 2) → ℝ) (ε : ℕ → ℝ),
      C ⊆ Set.Icc 0 1 ∧ IsGeneralizedCantorSet C (fun _ ↦ 2) aEnd bEnd ∧
      (∀ ω, aEnd 0 ω = 0 ∧ bEnd 0 ω = 1) ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k < ω' k →
        bEnd (k + 1) ω < aEnd (k + 1) ω' ∧ aEnd (k + 1) ω' - bEnd (k + 1) ω = ε (k + 1)) ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
        ∀ x ∈ Set.Icc (aEnd (k + 1) ω) (bEnd (k + 1) ω),
        ∀ y ∈ Set.Icc (aEnd (k + 1) ω') (bEnd (k + 1) ω'), ε (k + 1) ≤ |x - y|) ∧
      (∀ n, 1 ≤ n → 0 < ε n) ∧ StrictAntiOn ε (Set.Ici 1) ∧ dimH C = 0 ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
        Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) / (-Real.log (2 * ε (n + 1)))) ∧
      0 < Filter.limsup (fun n : ℕ ↦
        Real.log (∏ _j ∈ Finset.Icc 1 n, (2 : ℝ)) / (-Real.log (2 * ε (n + 1))))
        Filter.atTop := by
  let C : Set ℝ := ⋂ k : ℕ, ⋃ ω : ℕ → Fin 2, Set.Icc (cliffLeft k ω) (cliffRight k ω)
  have hle : ∀ k ω, cliffLeft k ω ≤ cliffRight k ω := fun k ω ↦ by
    dsimp [cliffRight]; linarith [cliffLen_pos k]
  have ha_mono : ∀ k ω, cliffLeft k ω ≤ cliffLeft (k + 1) ω := fun k ω ↦ by
    simp only [cliffLeft]; split_ifs <;> linarith [cliffLen_succ_le_third k, cliffLen_pos k]
  have hb_anti : ∀ k ω, cliffRight (k + 1) ω ≤ cliffRight k ω := fun k ω ↦ by
    dsimp [cliffRight]; simp only [cliffLeft]
    split_ifs <;> linarith [cliffLen_succ_le_third k, cliffLen_pos k]
  have hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → cliffRight k ω = cliffRight k ω' :=
    fun k ω ω' h ↦ by dsimp [cliffRight]; rw [cliffLeft_congr k ω ω' h]
  have hε_succ_lt : ∀ n, 1 ≤ n → cliffGap (n + 1) < cliffGap n := fun n hn ↦ by
    rcases n with _ | m
    · omega
    · exact (cliffGap_lt_cliffLen (m + 1)).trans_le
        ((cliffLen_succ_le_third m).trans (third_mul_cliffLen_le_cliffGap m))
  have hε_anti : StrictAntiOn cliffGap (Set.Ici 1) := by
    intro a ha b hb hab; clear hb
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hε_succ_lt a ha
      · exact (hε_succ_lt m (by simp [Set.mem_Ici] at ha; omega)).trans (ih hlt)
  have hexact_gap : ∀ k (ω ω' : ℕ → Fin 2), (∀ j < k, ω j = ω' j) → ω k < ω' k →
      cliffRight (k + 1) ω < cliffLeft (k + 1) ω' ∧
        cliffLeft (k + 1) ω' - cliffRight (k + 1) ω = cliffGap (k + 1) := by
    intro k ω ω' hpre hlt
    have hω0 : (ω k).1 = 0 := by have := (ω' k).2; omega
    have hω'1 : (ω' k).1 ≠ 0 := by omega
    have hbase := cliffLeft_congr k ω ω' hpre
    have hdiff : cliffLeft (k + 1) ω' - cliffRight (k + 1) ω = cliffGap (k + 1) := by
      simp only [cliffRight, cliffLeft, cliffGap, hω0, hω'1, ↓reduceIte, hbase]; ring
    exact ⟨by linarith [cliffGap_pos (Nat.le_add_left 1 k)], hdiff⟩
  have hsep : ∀ k (ω ω' : ℕ → Fin 2), (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (cliffLeft (k + 1) ω) (cliffRight (k + 1) ω),
      ∀ y ∈ Set.Icc (cliffLeft (k + 1) ω') (cliffRight (k + 1) ω'),
        cliffGap (k + 1) ≤ |x - y| := by
    intro k ω ω' hpre hne x hx y hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := (hexact_gap k ω ω' hpre hlt).2; rw [abs_sub_comm]
      exact (by linarith [hx.2, hy.1] : cliffGap (k + 1) ≤ y - x).trans (le_abs_self (y - x))
    · have hgap := (hexact_gap k ω' ω (fun j hj ↦ (hpre j hj).symm) hgt).2
      exact (by linarith [hy.2, hx.1] : cliffGap (k + 1) ≤ x - y).trans (le_abs_self (x - y))
  have hC_sub : C ⊆ Set.Icc 0 1 := fun x hx ↦ by
    obtain ⟨ω, hω⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0)
    simpa [cliffLeft, cliffRight, cliffLen] using hω
  exact ⟨C, cliffLeft, cliffRight, cliffGap, hC_sub,
    ⟨fun _ _ ↦ by norm_num, hle, ha_mono, hb_anti, cliffLeft_congr, hb_dep, rfl⟩,
    fun ω ↦ ⟨rfl, by simp [cliffRight, cliffLeft, cliffLen]⟩,
    hexact_gap, hsep, fun _ hn ↦ cliffGap_pos hn, hε_anti, cliffCantor_dimH_eq_zero,
    cliffRatio_bdd_and_limsup_pos.1, cliffRatio_bdd_and_limsup_pos.2⟩

end LimsupCounterexample

end ExpressibleSet

end Papers.arxiv_2605_26839
