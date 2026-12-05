module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagata Acharya, "A Gauge Sign Rule for
   Quantum Rotor Networks", arXiv:2609.18969 (v1), https://arxiv.org/abs/2609.18969. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2609_18969.Connection

/-!
# The Gauge Sign Rule for Quantum Rotor Networks

Formalizes Section 2.1–2.2 ("The sign rule", Eqs. (1)–(4)) and the truncated charge-basis
equivalence from Section 6 of Swagata Acharya, *A Gauge Sign Rule for Quantum Rotor Networks*
(`arXiv:2609.18969v1`).

## Main declarations

* `Papers.arxiv_2609_18969.RotorNetwork`: a quantum rotor network on a simple graph
  $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with charging energy $E_C$, gate charges $n_{g,i}$,
  symmetric positive Josephson couplings $E_{ij} > 0$, and compact $U(1)$ link connection
  $\theta_{ij}$.
* `Papers.arxiv_2609_18969.RotorNetwork.hopElement` and `chargingTerm`: charge-basis
  off-diagonal Cooper-pair hopping element $-\frac{1}{2} E_{ij} e^{-i\theta_{ij}}$ and
  diagonal charging energy $\sum_i 4 E_C (n_i - n_{g,i})^2$.
* `Papers.arxiv_2609_18969.RotorNetwork.IsSignFreeUnder` and `IsSignFree`: existence of a
  (possibly nonlinear) diagonal basis phase rotation $|\mathbf{n}\rangle \mapsto
  e^{i f(\mathbf{n})}|\mathbf{n}\rangle$ making every off-diagonal element real and non-positive.
* `Papers.arxiv_2609_18969.RotorNetwork.isSignFreeUnder_iff_cocycle`: equivalence between
  stoquasticity under $f$ and the coboundary condition
  $f(\mathbf{n}) - f(\mathbf{n} + \mathbf{e}_i - \mathbf{e}_j) \equiv \theta_{ij} \pmod{2\pi}$.
* `Papers.arxiv_2609_18969.RotorNetwork.gauge_sign_rule`: the main theorem that a quantum
  rotor network is sign-free in the charge basis if and only if every cycle of $\mathcal{G}$
  has vanishing loop flux modulo $2\pi$.
* `Papers.arxiv_2609_18969.RotorNetwork.isSignFree_of_isAcyclic` and
  `truncated_gauge_sign_rule`: tree/forest sign-freeness corollary and finite-truncation
  ($|n_i| \le n_{\max}$, $n_{\max} \ge 1$) equivalence.

## Source correspondence

* `paper.tex` (`\label{eq:rotor}`, Section 2.2 lines 104–156, and Section 6 lines 501–503).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18969

open SimpleGraph

universe u

/-- A quantum rotor network on a simple graph `G`:
$\hat H = \sum_i 4 E_C (\hat n_i - n_{g,i})^2 -
\sum_{\langle ij\rangle} E_{ij} \cos(\hat\phi_i - \hat\phi_j - \theta_{ij})$
with $E_{ij} > 0$ on edges and skew-symmetric link phases $\theta_{ij} = -\theta_{ji}$. -/
@[ext]
structure RotorNetwork {V : Type u} (G : SimpleGraph V) where
  /-- On-site charging energy scale $E_C$. -/
  chargingEnergy : ℝ
  /-- Gate offset charges $n_{g,i}$ at each site. -/
  gateCharge : V → ℝ
  /-- Symmetric Josephson link couplings $E_{ij} = E_{ji}$. -/
  coupling : V → V → ℝ
  /-- Symmetry of Josephson couplings: $E_{ij} = E_{ji}$. -/
  coupling_symm : ∀ u v : V, coupling u v = coupling v u
  /-- Positivity of Josephson couplings $E_{ij} > 0$ on edges of `G`. -/
  coupling_pos : ∀ ⦃u v : V⦄, G.Adj u v → 0 < coupling u v
  /-- Compact $U(1)$ link connection $\theta_{ij}$. -/
  connection : U1Connection G

/-- Integer charge configurations $\mathbf{n} : V \to \mathbb{Z}$ on all sites. -/
abbrev ChargeConfig (V : Type u) := V → ℤ

/-- Finitely supported integer charge configurations $\mathbf{n} : V \to_0 \mathbb{Z}$, enabling
linear gauge potentials $f(\mathbf{n}) = \sum_{i \in V} \alpha_i n_i$ on arbitrary (possibly
infinite) graphs. -/
abbrev FinSuppChargeConfig (V : Type u) := V →₀ ℤ

/-- Truncated integer charge configurations $|n_i| \le n_{\max}$ at every site (local Hilbert
space dimension $d = 2 n_{\max} + 1$, Section 6). -/
abbrev TruncChargeConfig (V : Type u) (nMax : ℕ) :=
  V → Set.Icc (-(nMax : ℤ)) (nMax : ℤ)

namespace RotorNetwork

variable {V : Type u} {G : SimpleGraph V}

/-- Replace the $U(1)$ link connection of a rotor network while keeping $E_C$, $n_g$, and $E_{ij}$
fixed. -/
def withConnection (R : RotorNetwork G) (θ : U1Connection G) : RotorNetwork G where
  chargingEnergy := R.chargingEnergy
  gateCharge := R.gateCharge
  coupling := R.coupling
  coupling_symm := R.coupling_symm
  coupling_pos := R.coupling_pos
  connection := θ

@[simp]
theorem withConnection_connection (R : RotorNetwork G) (θ : U1Connection G) :
    (R.withConnection θ).connection = θ :=
  rfl

@[simp]
theorem withConnection_coupling (R : RotorNetwork G) (θ : U1Connection G) :
    (R.withConnection θ).coupling = R.coupling :=
  rfl

@[simp]
theorem withConnection_chargingEnergy (R : RotorNetwork G) (θ : U1Connection G) :
    (R.withConnection θ).chargingEnergy = R.chargingEnergy :=
  rfl

@[simp]
theorem withConnection_gateCharge (R : RotorNetwork G) (θ : U1Connection G) :
    (R.withConnection θ).gateCharge = R.gateCharge :=
  rfl

/-- The unfrustrated reference rotor network obtained by setting $\theta_{ij} = 0$. -/
def zeroFlux (R : RotorNetwork G) : RotorNetwork G :=
  R.withConnection 0

@[simp]
theorem zeroFlux_connection (R : RotorNetwork G) :
    R.zeroFlux.connection = 0 :=
  rfl

@[simp]
theorem zeroFlux_chargingEnergy (R : RotorNetwork G) :
    R.zeroFlux.chargingEnergy = R.chargingEnergy :=
  rfl

@[simp]
theorem zeroFlux_gateCharge (R : RotorNetwork G) :
    R.zeroFlux.gateCharge = R.gateCharge :=
  rfl

@[simp]
theorem zeroFlux_coupling (R : RotorNetwork G) :
    R.zeroFlux.coupling = R.coupling :=
  rfl

/-- Single-Cooper-pair hop $\mathbf{n} \mapsto \mathbf{n} + \mathbf{e}_i - \mathbf{e}_j$ on
finitely supported charge configurations. -/
noncomputable def hopFinSuppConfig (n : FinSuppChargeConfig V) (i j : V) :
    FinSuppChargeConfig V :=
  n + Finsupp.single i 1 - Finsupp.single j 1

@[simp]
theorem hopFinSuppConfig_self (n : FinSuppChargeConfig V) (i : V) :
    hopFinSuppConfig n i i = n := by
  simp [hopFinSuppConfig]

/-- Single-Cooper-pair hop $\mathbf{n} \mapsto \mathbf{n} + \mathbf{e}_i - \mathbf{e}_j$ on
all charge configurations $V \to \mathbb{Z}$. -/
noncomputable def hopConfig (n : ChargeConfig V) (i j : V) : ChargeConfig V := by
  classical
  exact fun k ↦ n k + (if k = i then 1 else 0) - (if k = j then 1 else 0)

/-- Single-Cooper-pair hop on truncated charge configurations $|n_k| \le n_{\max}$: maps
$\mathbf{n} \mapsto \mathbf{n} + \mathbf{e}_i - \mathbf{e}_j$ when $i \neq j$ and the target
configuration remains within $[-n_{\max}, n_{\max}]$ at every site, and acts as the identity
otherwise. -/
noncomputable def hopTruncConfig {nMax : ℕ} (n : TruncChargeConfig V nMax) (i j : V) :
    TruncChargeConfig V nMax := by
  classical
  by_cases h : i ≠ j ∧ (n i : ℤ) + 1 ≤ (nMax : ℤ) ∧ -(nMax : ℤ) ≤ (n j : ℤ) - 1
  · intro k
    by_cases hki : k = i
    · refine ⟨(n i : ℤ) + 1, ?_, ?_⟩
      · have hi := (n i).2.1
        omega
      · exact h.2.1
    · by_cases hkj : k = j
      · refine ⟨(n j : ℤ) - 1, ?_, ?_⟩
        · exact h.2.2
        · have hj := (n j).2.2
          omega
      · exact n k
  · exact n

/-- Single-Cooper-pair state $|\mathbf{e}_v\rangle$ in the truncated charge basis with
$n_{\max} \ge 1$, having charge $1$ at site $v$ and $0$ elsewhere. -/
noncomputable def singlePairTruncState (nMax : ℕ) (hnMax : 1 ≤ nMax) (v : V) :
    TruncChargeConfig V nMax := by
  classical
  intro k
  by_cases hkv : k = v
  · exact ⟨1, by omega, by omega⟩
  · exact ⟨0, by omega, by omega⟩

theorem singlePairTruncState_apply_self {nMax : ℕ} (hnMax : 1 ≤ nMax) (v : V) :
    ((singlePairTruncState nMax hnMax v v : Set.Icc (-(nMax : ℤ)) (nMax : ℤ)) : ℤ) = 1 := by
  classical
  simp [singlePairTruncState]

theorem singlePairTruncState_apply_of_ne {nMax : ℕ} (hnMax : 1 ≤ nMax) {k v : V} (hkv : k ≠ v) :
    ((singlePairTruncState nMax hnMax v k : Set.Icc (-(nMax : ℤ)) (nMax : ℤ)) : ℤ) = 0 := by
  classical
  simp [singlePairTruncState, hkv]

theorem hopTruncConfig_apply_left {nMax : ℕ} (n : TruncChargeConfig V nMax) {i j : V}
    (h : i ≠ j ∧ (n i : ℤ) + 1 ≤ (nMax : ℤ) ∧ -(nMax : ℤ) ≤ (n j : ℤ) - 1) :
    ((hopTruncConfig n i j i : Set.Icc (-(nMax : ℤ)) (nMax : ℤ)) : ℤ) = (n i : ℤ) + 1 := by
  classical
  simp [hopTruncConfig, h]

theorem hopTruncConfig_apply_right {nMax : ℕ} (n : TruncChargeConfig V nMax) {i j : V}
    (h : i ≠ j ∧ (n i : ℤ) + 1 ≤ (nMax : ℤ) ∧ -(nMax : ℤ) ≤ (n j : ℤ) - 1) :
    ((hopTruncConfig n i j j : Set.Icc (-(nMax : ℤ)) (nMax : ℤ)) : ℤ) = (n j : ℤ) - 1 := by
  classical
  simp [hopTruncConfig, h, h.1.symm]

theorem hopTruncConfig_apply_of_ne {nMax : ℕ} (n : TruncChargeConfig V nMax) {i j k : V}
    (h : i ≠ j ∧ (n i : ℤ) + 1 ≤ (nMax : ℤ) ∧ -(nMax : ℤ) ≤ (n j : ℤ) - 1)
    (hki : k ≠ i) (hkj : k ≠ j) :
    ((hopTruncConfig n i j k : Set.Icc (-(nMax : ℤ)) (nMax : ℤ)) : ℤ) = (n k : ℤ) := by
  classical
  simp [hopTruncConfig, h, hki, hkj]

theorem hopTruncConfig_singlePairTruncState {nMax : ℕ} (hnMax : 1 ≤ nMax) {u v : V}
    (huv : u ≠ v) :
    hopTruncConfig (singlePairTruncState nMax hnMax v) u v =
      singlePairTruncState nMax hnMax u := by
  classical
  funext k
  ext
  have hu_val := singlePairTruncState_apply_of_ne hnMax huv
  have hv_val := singlePairTruncState_apply_self hnMax v
  have hcond : u ≠ v ∧
      ((singlePairTruncState nMax hnMax v u : ℤ) + 1 ≤ (nMax : ℤ)) ∧
      (-(nMax : ℤ) ≤ (singlePairTruncState nMax hnMax v v : ℤ) - 1) := by
    rw [hu_val, hv_val]
    exact ⟨huv, by omega, by omega⟩
  by_cases hku : k = u
  · subst hku
    rw [hopTruncConfig_apply_left _ hcond, hu_val, singlePairTruncState_apply_self hnMax k]
    ring
  · by_cases hkv : k = v
    · subst hkv
      rw [hopTruncConfig_apply_right _ hcond, hv_val, singlePairTruncState_apply_of_ne hnMax hku]
      ring
    · rw [hopTruncConfig_apply_of_ne _ hcond hku hkv,
        singlePairTruncState_apply_of_ne hnMax hkv,
        singlePairTruncState_apply_of_ne hnMax hku]

/-- Diagonal charging energy $\sum_{i \in V} 4 E_C (n_i - n_{g,i})^2$ in the charge basis
(Eq. (1)). -/
def chargingTerm [Fintype V] (R : RotorNetwork G) (n : ChargeConfig V) : ℝ :=
  ∑ i : V, 4 * R.chargingEnergy * ((n i : ℝ) - R.gateCharge i) ^ 2

theorem chargingTerm_def [Fintype V] (R : RotorNetwork G) (n : ChargeConfig V) :
    R.chargingTerm n = ∑ i : V, 4 * R.chargingEnergy * ((n i : ℝ) - R.gateCharge i) ^ 2 :=
  rfl

/-- Off-diagonal charge-basis matrix element
$\langle \dots, n_i+1, n_j-1, \dots | \hat H | \dots, n_i, n_j, \dots \rangle =
-\frac{1}{2} E_{ij} e^{-i \theta_{ij}}$ (Eq. (2)). -/
noncomputable def hopElement (R : RotorNetwork G) (i j : V) : ℂ :=
  -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
    Complex.exp (-Complex.I * (R.connection.phase i j : ℂ))

theorem hopElement_def (R : RotorNetwork G) (i j : V) :
    R.hopElement i j =
      -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
        Complex.exp (-Complex.I * (R.connection.phase i j : ℂ)) :=
  rfl

/-- Off-diagonal hopping element after a diagonal basis phase rotation
$|\mathbf{n}\rangle \mapsto e^{i f(\mathbf{n})} |\mathbf{n}\rangle$. -/
noncomputable def rotatedHopElement (R : RotorNetwork G)
    (f : FinSuppChargeConfig V → ℝ) (n : FinSuppChargeConfig V) (i j : V) : ℂ :=
  Complex.exp (Complex.I * ((f n : ℂ) - (f (hopFinSuppConfig n i j) : ℂ))) * R.hopElement i j

/-- A rotor network is *sign-free (stoquastic) under `f`* in the charge basis if after rotating
basis states by $|\mathbf{n}\rangle \mapsto e^{i f(\mathbf{n})} |\mathbf{n}\rangle$, every
single-Cooper-pair hopping element across an edge of `G` is real and non-positive. -/
def IsSignFreeUnder (R : RotorNetwork G) (f : FinSuppChargeConfig V → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj i j → ∀ n : FinSuppChargeConfig V,
    (R.rotatedHopElement f n i j).im = 0 ∧ (R.rotatedHopElement f n i j).re ≤ 0

/-- Existence of a diagonal basis phase rotation rendering the rotor network sign-free in the
charge basis. -/
def IsSignFree (R : RotorNetwork G) : Prop :=
  ∃ f : FinSuppChargeConfig V → ℝ, R.IsSignFreeUnder f

private theorem neg_half_mul_exp_mul_I_nonpos_iff {E φ : ℝ} (hE : 0 < E) :
    (-(1 / 2 : ℂ) * (E : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).im = 0 ∧
      (-(1 / 2 : ℂ) * (E : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re ≤ 0 ↔
        (φ : Real.Angle) = 0 := by
  have hmul :
      -(1 / 2 : ℂ) * (E : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
        ((-(1 / 2) * E * Real.cos φ : ℝ) : ℂ) +
          ((-(1 / 2) * E * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
    push_cast
    ring
  rw [hmul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  have hcoeff_ne : -(1 / 2 : ℝ) * E ≠ 0 := by linarith
  have hcoeff_neg : -(1 / 2 : ℝ) * E < 0 := by linarith
  have hcos_iff : Real.cos φ = 1 ↔ (φ : Real.Angle) = 0 := by
    simp [Real.cos_eq_one_iff, Real.Angle.coe_eq_zero_iff, zsmul_eq_mul]
  rw [← hcos_iff]
  constructor
  · rintro ⟨him, hre⟩
    have hsin : Real.sin φ = 0 := by
      rcases mul_eq_zero.mp him with h0 | h0
      · exact False.elim (hcoeff_ne h0)
      · exact h0
    have hcos_nonneg : 0 ≤ Real.cos φ := by
      nlinarith
    have hsq := Real.sin_sq_add_cos_sq φ
    rw [hsin] at hsq
    nlinarith
  · intro hcos
    have hsin_sq : Real.sin φ ^ 2 = 0 := by
      have hsq := Real.sin_sq_add_cos_sq φ
      rw [hcos] at hsq
      linarith
    have hsin : Real.sin φ = 0 := sq_eq_zero_iff.mp hsin_sq
    exact ⟨by simp [hsin], by rw [hcos]; linarith⟩

private theorem rotatedHopElement_eq (R : RotorNetwork G)
    (f : FinSuppChargeConfig V → ℝ) (n : FinSuppChargeConfig V) (i j : V) :
    R.rotatedHopElement f n i j =
      -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
        Complex.exp (Complex.I * (((f n - f (hopFinSuppConfig n i j) -
          R.connection.phase i j : ℝ) : ℂ))) := by
  simp only [rotatedHopElement, hopElement]
  calc
    Complex.exp (Complex.I * ((f n : ℂ) - (f (hopFinSuppConfig n i j) : ℂ))) *
        (-(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
          Complex.exp (-Complex.I * (R.connection.phase i j : ℂ)))
        = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
            (Complex.exp (Complex.I * ((f n : ℂ) - (f (hopFinSuppConfig n i j) : ℂ))) *
              Complex.exp (-Complex.I * (R.connection.phase i j : ℂ))) := by ring
    _ = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
          Complex.exp (Complex.I * ((f n : ℂ) - (f (hopFinSuppConfig n i j) : ℂ)) +
            -Complex.I * (R.connection.phase i j : ℂ)) := by
          rw [← Complex.exp_add]
    _ = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
          Complex.exp (Complex.I * (((f n - f (hopFinSuppConfig n i j) -
            R.connection.phase i j : ℝ) : ℂ))) := by
          congr 2
          push_cast
          ring

/-- **Coboundary Criterion (Eq. (4))**: a diagonal basis phase rotation $f$ renders the rotor
Hamiltonian sign-free if and only if $f(\mathbf{n}) -
f(\mathbf{n} + \mathbf{e}_i - \mathbf{e}_j) \equiv \theta_{ij} \pmod{2\pi}$ on every edge and
charge configuration. -/
theorem isSignFreeUnder_iff_cocycle (R : RotorNetwork G) (f : FinSuppChargeConfig V → ℝ) :
    R.IsSignFreeUnder f ↔
      ∀ ⦃i j : V⦄, G.Adj i j → ∀ n : FinSuppChargeConfig V,
        ((f n - f (hopFinSuppConfig n i j) : ℝ) : Real.Angle) =
          (R.connection.phase i j : Real.Angle) := by
  refine ⟨fun h i j hadj n ↦ ?_, fun h i j hadj n ↦ ?_⟩
  · have hrot := h hadj n
    rw [rotatedHopElement_eq] at hrot
    have h0 := (neg_half_mul_exp_mul_I_nonpos_iff (R.coupling_pos hadj)).mp hrot
    simp only [Real.Angle.coe_sub, sub_eq_zero] at h0
    exact h0
  · rw [rotatedHopElement_eq]
    refine (neg_half_mul_exp_mul_I_nonpos_iff (R.coupling_pos hadj)).mpr ?_
    simp only [Real.Angle.coe_sub, sub_eq_zero]
    exact h hadj n

/-- Transport of a single Cooper pair along a walk `p : G.Walk u v`, applying
$\mathbf{n} \mapsto \mathbf{n} + \mathbf{e}_a - \mathbf{e}_b$ at each step $(a, b)$. -/
noncomputable def walkHopFinSupp {u v : V} :
    G.Walk u v → FinSuppChargeConfig V → FinSuppChargeConfig V
  | .nil, n₀ => n₀
  | @Walk.cons _ _ a b _ _ p, n₀ => walkHopFinSupp p (hopFinSuppConfig n₀ a b)

theorem walkHopFinSupp_eq {u v : V} (p : G.Walk u v) (n₀ : FinSuppChargeConfig V) :
    walkHopFinSupp p n₀ = n₀ + Finsupp.single u 1 - Finsupp.single v 1 := by
  induction p generalizing n₀ with
  | nil => simp [walkHopFinSupp]
  | @cons a b c h p ih =>
    rw [walkHopFinSupp, ih]
    simp only [hopFinSuppConfig]
    abel

@[simp]
theorem walkHopFinSupp_closed {v : V} (c : G.Walk v v) (n₀ : FinSuppChargeConfig V) :
    walkHopFinSupp c n₀ = n₀ := by
  rw [walkHopFinSupp_eq]
  abel

private theorem walk_cocycle_angle (R : RotorNetwork G) {f : FinSuppChargeConfig V → ℝ}
    (hf : R.IsSignFreeUnder f) {u v : V} (p : G.Walk u v) (n₀ : FinSuppChargeConfig V) :
    ((f n₀ - f (walkHopFinSupp p n₀) : ℝ) : Real.Angle) =
      (R.connection.walkPhase p : Real.Angle) := by
  have hcoc := (isSignFreeUnder_iff_cocycle R f).mp hf
  induction p generalizing n₀ with
  | nil => simp [walkHopFinSupp]
  | @cons a b c h p ih =>
    rw [walkHopFinSupp, U1Connection.walkPhase_cons, Real.Angle.coe_add]
    have hstep := hcoc h n₀
    have hrest := ih (hopFinSuppConfig n₀ a b)
    simp only [Real.Angle.coe_sub] at hstep hrest ⊢
    rw [← hstep, ← hrest]
    abel

/-- **The Gauge Sign Rule (Section 2.2)**: a quantum rotor network on an arbitrary graph
$\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with $E_{ij} > 0$ is sign-free (stoquastic) in the
charge basis under some (possibly nonlinear) diagonal basis phase rotation if and only if
every cycle of $\mathcal{G}$ has vanishing Wilson loop flux modulo $2\pi$. -/
theorem gauge_sign_rule (R : RotorNetwork G) :
    R.IsSignFree ↔ R.connection.IsFluxFree := by
  constructor
  · rintro ⟨f, hf⟩ v c _
    have hloop := walk_cocycle_angle R hf c 0
    rw [walkHopFinSupp_closed, sub_self, Real.Angle.coe_zero] at hloop
    exact hloop.symm
  · intro hflux
    obtain ⟨α, hα⟩ := (U1Connection.isFluxFree_iff_exists_potential R.connection).mp hflux
    let f : FinSuppChargeConfig V → ℝ := fun n ↦ -n.sum (fun i c ↦ α i * (c : ℝ))
    refine ⟨f, (isSignFreeUnder_iff_cocycle R f).mpr fun i j hadj n ↦ ?_⟩
    classical
    let s : Finset V := n.support ∪ {i, j}
    have hf_eq : ∀ m : FinSuppChargeConfig V, m.support ⊆ s →
        f m = -∑ k ∈ s, α k * (m k : ℝ) := by
      intro m hm
      dsimp [f]
      congr 1
      rw [Finsupp.sum]
      refine Finset.sum_subset hm fun k _ hk ↦ ?_
      simp [Finsupp.notMem_support_iff.mp hk]
    have hn_sub : n.support ⊆ s := Finset.subset_union_left
    have hhop_sub : (hopFinSuppConfig n i j).support ⊆ s := by
      intro k hk
      simp only [hopFinSuppConfig, Finsupp.mem_support_iff, Finsupp.coe_sub, Finsupp.coe_add,
        Pi.sub_apply, Pi.add_apply, Finsupp.single_apply] at hk
      simp only [s, Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hki : k = i
      · exact Or.inr (Or.inl hki)
      · by_cases hkj : k = j
        · exact Or.inr (Or.inr hkj)
        · left
          have hik : i ≠ k := Ne.symm hki
          have hjk : j ≠ k := Ne.symm hkj
          simp only [hik, ↓reduceIte, hjk, add_zero, sub_zero] at hk
          exact hk
    have hdiff : f n - f (hopFinSuppConfig n i j) = α i - α j := by
      rw [hf_eq n hn_sub, hf_eq (hopFinSuppConfig n i j) hhop_sub, neg_sub_neg,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ s,
          α k * ((hopFinSuppConfig n i j) k : ℝ) - α k * (n k : ℝ) =
            (if k = i then α i else 0) - (if k = j then α j else 0) := by
        intro k _
        simp only [hopFinSuppConfig, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply,
          Pi.add_apply, Finsupp.single_apply]
        by_cases hki : k = i <;> by_cases hkj : k = j
        · subst hki hkj
          simp
        · subst hki
          have hjk : j ≠ k := Ne.symm hkj
          simp only [↓reduceIte, hjk, hkj, Int.cast_add, Int.cast_one, sub_zero]
          ring
        · subst hkj
          have hik : i ≠ k := Ne.symm hki
          simp only [hik, ↓reduceIte, hki, add_zero, Int.cast_sub, Int.cast_one]
          ring
        · have hik : i ≠ k := Ne.symm hki
          have hjk : j ≠ k := Ne.symm hkj
          simp [hik, hjk, hki, hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hi_mem : i ∈ s := Finset.mem_union_right _ (by simp)
      have hj_mem : j ∈ s := Finset.mem_union_right _ (by simp)
      simp [Finset.sum_ite_eq', hi_mem, hj_mem]
    rw [hdiff]
    exact (hα hadj).symm

/-- On any acyclic graph (tree or forest), every quantum rotor network is sign-free in the
charge basis (Section 2.2, line 154). -/
theorem isSignFree_of_isAcyclic (hG : G.IsAcyclic) (R : RotorNetwork G) : R.IsSignFree :=
  (gauge_sign_rule R).mpr (U1Connection.isFluxFree_of_isAcyclic hG R.connection)

/-- Gate charges $n_{g,i}$ sit on the diagonal throughout and do not affect sign-freeness
(Section 2.2, line 152). -/
theorem isSignFree_gateCharge_iff (R : RotorNetwork G) (ng' : V → ℝ) :
    ({ R with gateCharge := ng' } : RotorNetwork G).IsSignFree ↔ R.IsSignFree := by
  simp [gauge_sign_rule]

/-- Sign-freeness on the truncated Hilbert space $|n_i| \le n_{\max}$ ($n_{\max} \ge 1$,
Section 6): existence of a diagonal basis phase rotation
$f : \mathrm{TruncChargeConfig}\,V\,n_{\max} \to \mathbb{R}$ making every allowed
single-Cooper-pair hop real and non-positive. -/
def IsTruncSignFree (R : RotorNetwork G) (nMax : ℕ) : Prop :=
  ∃ f : TruncChargeConfig V nMax → ℝ,
    ∀ ⦃i j : V⦄, G.Adj i j → ∀ n : TruncChargeConfig V nMax,
      (n i : ℤ) + 1 ≤ (nMax : ℤ) → -(nMax : ℤ) ≤ (n j : ℤ) - 1 →
        let z := Complex.exp (Complex.I * ((f n : ℂ) - (f (hopTruncConfig n i j) : ℂ))) *
          R.hopElement i j
        z.im = 0 ∧ z.re ≤ 0

/-- **Truncated Gauge Sign Rule (Section 6)**: on any finite $N$-site network with charge
cutoff $n_{\max} \ge 1$ (Hilbert-space dimension $(2 n_{\max} + 1)^N$), the truncated rotor
Hamiltonian on $|n_i| \le n_{\max}$ is sign-free under a diagonal basis phase rotation if and
only if every cycle of $\mathcal{G}$ has vanishing Wilson loop flux modulo $2\pi$. -/
theorem truncated_gauge_sign_rule [Finite V] (R : RotorNetwork G) {nMax : ℕ} (hnMax : 1 ≤ nMax) :
    R.IsTruncSignFree nMax ↔ R.connection.IsFluxFree := by
  constructor
  · rintro ⟨f, hf⟩ v c _
    have hwalk : ∀ {a b : V} (p : G.Walk a b),
        ((f (singlePairTruncState nMax hnMax b) -
          f (singlePairTruncState nMax hnMax a) : ℝ) : Real.Angle) =
            (R.connection.walkPhase p : Real.Angle) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z h p ih =>
        have hxy : x ≠ y := h.ne
        have hstep := hf h (singlePairTruncState nMax hnMax y)
          (by rw [singlePairTruncState_apply_of_ne hnMax hxy]; omega)
          (by rw [singlePairTruncState_apply_self hnMax y]; omega)
        dsimp only at hstep
        rw [hopTruncConfig_singlePairTruncState hnMax hxy] at hstep
        have hrot_eq :
            Complex.exp (Complex.I * ((f (singlePairTruncState nMax hnMax y) : ℂ) -
              (f (singlePairTruncState nMax hnMax x) : ℂ))) * R.hopElement x y =
              -(1 / 2 : ℂ) * (R.coupling x y : ℂ) *
                Complex.exp (Complex.I * (((f (singlePairTruncState nMax hnMax y) -
                  f (singlePairTruncState nMax hnMax x) -
                    R.connection.phase x y : ℝ) : ℂ))) := by
          simp only [hopElement]
          calc
            Complex.exp (Complex.I * ((f (singlePairTruncState nMax hnMax y) : ℂ) -
                (f (singlePairTruncState nMax hnMax x) : ℂ))) *
                (-(1 / 2 : ℂ) * (R.coupling x y : ℂ) *
                  Complex.exp (-Complex.I * (R.connection.phase x y : ℂ)))
                = -(1 / 2 : ℂ) * (R.coupling x y : ℂ) *
                    (Complex.exp (Complex.I * ((f (singlePairTruncState nMax hnMax y) : ℂ) -
                      (f (singlePairTruncState nMax hnMax x) : ℂ))) *
                      Complex.exp (-Complex.I * (R.connection.phase x y : ℂ))) := by ring
            _ = -(1 / 2 : ℂ) * (R.coupling x y : ℂ) *
                  Complex.exp (Complex.I * ((f (singlePairTruncState nMax hnMax y) : ℂ) -
                    (f (singlePairTruncState nMax hnMax x) : ℂ)) +
                    -Complex.I * (R.connection.phase x y : ℂ)) := by
                  rw [← Complex.exp_add]
            _ = -(1 / 2 : ℂ) * (R.coupling x y : ℂ) *
                  Complex.exp (Complex.I * (((f (singlePairTruncState nMax hnMax y) -
                    f (singlePairTruncState nMax hnMax x) -
                      R.connection.phase x y : ℝ) : ℂ))) := by
                  congr 2
                  push_cast
                  ring
        rw [hrot_eq] at hstep
        have hang := (neg_half_mul_exp_mul_I_nonpos_iff (R.coupling_pos h)).mp hstep
        simp only [Real.Angle.coe_sub, sub_eq_zero] at hang
        rw [U1Connection.walkPhase_cons, Real.Angle.coe_add, Real.Angle.coe_sub, ← hang, ← ih]
        simp only [Real.Angle.coe_sub]
        abel
    have hloop := hwalk c
    rw [sub_self, Real.Angle.coe_zero] at hloop
    exact hloop.symm
  · intro hflux
    obtain ⟨α, hα⟩ := (U1Connection.isFluxFree_iff_exists_potential R.connection).mp hflux
    classical
    have := Fintype.ofFinite V
    let f : TruncChargeConfig V nMax → ℝ := fun n ↦ -∑ k : V, α k * ((n k : ℤ) : ℝ)
    refine ⟨f, fun i j hadj n hi hj ↦ ?_⟩
    have hij : i ≠ j := hadj.ne
    have hcond : i ≠ j ∧ (n i : ℤ) + 1 ≤ (nMax : ℤ) ∧ -(nMax : ℤ) ≤ (n j : ℤ) - 1 :=
      ⟨hij, hi, hj⟩
    have hdiff : f n - f (hopTruncConfig n i j) = α i - α j := by
      simp only [f, neg_sub_neg, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ (Finset.univ : Finset V),
          α k * (((hopTruncConfig n i j) k : ℤ) : ℝ) - α k * ((n k : ℤ) : ℝ) =
            (if k = i then α i else 0) - (if k = j then α j else 0) := by
        intro k _
        by_cases hki : k = i
        · subst hki
          rw [hopTruncConfig_apply_left n hcond]
          simp only [↓reduceIte, hij, Int.cast_add, Int.cast_one, sub_zero]
          ring
        · by_cases hkj : k = j
          · subst hkj
            rw [hopTruncConfig_apply_right n hcond]
            simp only [hki, ↓reduceIte, Int.cast_sub, Int.cast_one]
            ring
          · rw [hopTruncConfig_apply_of_ne n hcond hki hkj]
            simp [hki, hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      simp
    have hrot_eq :
        Complex.exp (Complex.I * ((f n : ℂ) - (f (hopTruncConfig n i j) : ℂ))) *
          R.hopElement i j =
          -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
            Complex.exp (Complex.I * (((f n - f (hopTruncConfig n i j) -
              R.connection.phase i j : ℝ) : ℂ))) := by
      simp only [hopElement]
      calc
        Complex.exp (Complex.I * ((f n : ℂ) - (f (hopTruncConfig n i j) : ℂ))) *
            (-(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
              Complex.exp (-Complex.I * (R.connection.phase i j : ℂ)))
            = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
                (Complex.exp (Complex.I * ((f n : ℂ) - (f (hopTruncConfig n i j) : ℂ))) *
                  Complex.exp (-Complex.I * (R.connection.phase i j : ℂ))) := by ring
        _ = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
              Complex.exp (Complex.I * ((f n : ℂ) - (f (hopTruncConfig n i j) : ℂ)) +
                -Complex.I * (R.connection.phase i j : ℂ)) := by
              rw [← Complex.exp_add]
        _ = -(1 / 2 : ℂ) * (R.coupling i j : ℂ) *
              Complex.exp (Complex.I * (((f n - f (hopTruncConfig n i j) -
                R.connection.phase i j : ℝ) : ℂ))) := by
              congr 2
              push_cast
              ring
    dsimp only
    rw [hrot_eq]
    refine (neg_half_mul_exp_mul_I_nonpos_iff (R.coupling_pos hadj)).mpr ?_
    simp only [Real.Angle.coe_sub, sub_eq_zero]
    rw [← Real.Angle.coe_sub, hdiff, Real.Angle.coe_sub]
    exact (hα hadj).symm

end RotorNetwork

end Papers.arxiv_2609_18969
