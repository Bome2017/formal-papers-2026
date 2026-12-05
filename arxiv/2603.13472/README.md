# Formalization of `arXiv:2603.13472`

Lean 4 (`v4.36.0`) formalization of the mathematical models, cryptographic algorithms,
statistical/differential metrics, and security claims in Subhadip Rana, Sanku Paul, and
Mrinal Kanti Mandal, *"An Ideal Random Number Generator Based on Quantum Fluctuations and
Rotating Wheel for Secure Image Encryption"* (`arXiv:2603.13472`).

## Scope & Summary

All sound definitions, quantum kicked-rotor Floquet dynamics, rotating-wheel entropy
characterizations, lossless permutation-XOR encryption/decryption properties, and
statistical/perceptual metric theorems from `main.tex` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five security,
entropy, and range claims stated in the paper are formally disproved under all standing and local
hypotheses with explicit compiling counterexamples and sharp characterizations (documented in
`## Formalization Notes` below). Empirical desktop Python experiments, NIST SP 800-22 numerical
tables, image plots, and ablation tables (§5, §6.2, §6.10, §6.11, §7, §8) are outside the scope
of formal mathematical theorem proving.

## Source & Attribution

- **Title**: *An Ideal Random Number Generator Based on Quantum Fluctuations and Rotating Wheel for Secure Image Encryption*
- **Author(s)**: Subhadip Rana, Sanku Paul, Mrinal Kanti Mandal
- **Copyright**: Copyright © 2026 Subhadip Rana, Sanku Paul, Mrinal Kanti Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13472v1 (`arXiv:2603.13472v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Code License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Verified Statement Discrepancies and Formal Disproofs

Under all standing definitions and hypotheses of `arXiv:2603.13472`, five explicit security,
entropy, and range claims in `main.tex` do not hold as stated;
each is accompanied by a public compiling counterexample/disproof theorem under standard Lean
axioms together with the corresponding sharp positive characterization:

- **Chosen-plaintext security and claimed nonlinearity (§6.9, `main.tex:422`–`430`,
  `arXiv:2603.13472`):** The paper asserts that pixel shuffling introduces nonlinearity preventing
  linear propagation of plaintext differences into the ciphertext and securing the scheme against
  chosen-plaintext attacks. Under fixed permutation $\pi$ and keystream $R$,
  `Papers.arxiv_2603_13472.encrypt_xor_encrypt` proves $C_1 \oplus C_2 = \pi(P_1 \oplus P_2)$
  (strictly $\mathbb{F}_2$-affine and independent of $R$);
  `Papers.arxiv_2603_13472.cpa_recover_keystream` recovers $R \circ \pi$ from the single
  all-zero plaintext; and `Papers.arxiv_2603_13472.cpa_full_break` uniquely reconstructs $\pi$
  and decrypts every arbitrary challenge ciphertext using $1 + (\lfloor \log_2(MN) \rfloor + 1)$
  chosen plaintexts (18 queries for $256 \times 256$). The experiment at `main.tex:429` observes
  low SSIM between $P_1 \oplus P_2$ and $C_1 \oplus C_2$ only because the pixel-wise comparison
  does not invert $\pi$.
- **Single-bit / single-character key sensitivity (§6.7, `main.tex:418`–`419`, `arXiv:2603.13472`):**
  The tap formulas (`main.tex:107`–`116`) depend only on bytes $k_1, \dots, k_{27}$; bytes
  $k_{28}, \dots, k_{32}$ never enter $(x_0, y_0, z_0, w_0)$ under either operator-precedence
  reading (`Papers.arxiv_2603_13472.keyTaps_eq_of_eq_lt_27`,
  `Papers.arxiv_2603_13472.keyTapsAlt_eq_of_eq_lt_27`).
  `Papers.arxiv_2603_13472.keySensitivity_refuted` exhibits two valid 32-character printable
  ASCII keys (`keySensWitness1`, `keySensWitness2`) differing in a single bit of $k_{28}$
  (`'@'` vs `'A'`) that yield identical taps, rotation increment $\delta$, wheel keystreams, and
  ciphertexts.
- **Effective key space, brute-force estimate, and Grover search time (§6.8, `main.tex:420`–`421`,
  `arXiv:2603.13472`):** Because the 32-byte key enters the wheel generator solely through
  `TapTuple` of cardinality $2^{32}$, `Papers.arxiv_2603_13472.effectiveTapSpace_ncard_le`
  proves that the tap-derivation image has size at most $2^{32}$, and
  `Papers.arxiv_2603_13472.key32EncScheme_not_perfectlySecret` (via
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`) proves that the
  tap-factored 32-character key scheme cannot achieve `PerfectlySecret` whenever $MN > 4$ (in
  contrast to single-use encryption with a fresh uniform keystream, proved perfectly secret in
  `Papers.arxiv_2603_13472.idealKeystreamEncScheme_perfectlySecret`). In addition,
  `Papers.arxiv_2603_13472.keySpace_estimate_refuted` proves $1.9 \times 10^{63} < 95^{32} <
  2.0 \times 10^{63}$ (rather than $\approx 1.5 \times 10^{63}$), and
  `Papers.arxiv_2603_13472.grover_time_refuted` proves $\sqrt{95^{32}} / (10^{12} \cdot 365
  \cdot 86400) \in (10^{12}, 2 \times 10^{12})$ years (nearly 20 orders of magnitude below the
  claimed $10^{32}$ years).
- **Dynamic wheel increment $\delta$ well-definedness and unconditional ideal entropy $8$
  (Abstract, `main.tex:32`; §3.3, `main.tex:125`, `arXiv:2603.13472`):**
  `Papers.arxiv_2603_13472.exists_printableAsciiKey_tapX0_eq_tapY0` constructs a valid
  32-character printable ASCII key (`divByZeroKey`, 32 `'9'` characters) with $x_0 = y_0 = 86$,
  yielding $|x_0 - y_0| = 0$ in $\delta = \mathrm{int}((x_0 \oplus y_0)/|x_0 - y_0|)$. Moreover,
  `Papers.arxiv_2603_13472.exists_printableAsciiKey_nonideal_entropy` constructs a valid
  32-character printable ASCII key (`evenDeltaKey`) with $x_0 = 182 \ne 172 = y_0$, even
  $\delta = 2$, and all four taps even, proving that the 4-tap wheel output has Shannon entropy
  at most $7 < 8$ on every wheel permutation under both constant-increment and accelerating
  rotation schedules. Conversely, whenever $\delta$ is odd, both schedules achieve exact uniform
  histograms and ideal Shannon entropy $8$ (`wheelOutput_entropy_eq_eight_const`,
  `wheelOutput_entropy_eq_eight_accel`, witnessed by `idealEntropy_joint_witness`).
- **SSIM range $[0, 1]$ (§6.12, `main.tex:487`, `arXiv:2603.13472`):**
  `Papers.arxiv_2603_13472.ssim_nonneg_refuted` proves that complementary 8-bit grayscale
  images $X = (0, 255)$ and $Y = (255, 0)$ with standard stabilization constants
  $C_1 = (0.01 \cdot 255)^2$ and $C_2 = (0.03 \cdot 255)^2$ satisfy $\mathrm{SSIM}(X, Y) < 0$.
  The sharp range for nonnegative signals with $C_1, C_2 > 0$ is $[-1, 1]$
  (`Papers.arxiv_2603_13472.abs_imageSSIM_le_one`).

### Modeling & Convention Notes

- **Quantum kicked rotor carrier (§2, `main.tex:51–62`):** The paper defines the kicked rotor on
  the cylinder $x \in [-\pi, \pi]$ with Floquet operator $\hat{U} = e^{-i\hat{p}^2/2}
  e^{-iK\cos\hat{x}}$ and initial state $|p = 0\rangle$. We formalize the state space as the
  canonical Hilbert space $L^2(\mathrm{AddCircle}(2\pi), \mathbb{C})$ with normalized Haar measure
  and orthonormal momentum eigenbasis `fourierBasis` from `Mathlib.Analysis.Fourier.AddCircle`.
  Both $\hat{U}_K$ and $\hat{U}_0$ are constructed as unitary `LinearIsometryEquiv`s; parity
  symmetry yields $\langle \psi(t) | \hat{p} | \psi(t) \rangle = 0$ for all finite-energy evolved
  states, and integration by parts plus Parseval gives the exact one-kick energy
  $\langle E(1) \rangle = K^2 / 4$ ($25 / 4$ at $K = 5$, quantized to byte index $36$).
- **Dynamic wheel rotation schedule (§3.3, `main.tex:124–127`):** The prose states that the wheel
  rotation speed increases with parameter $\delta$ after each tapping step. To ensure full
  faithfulness, `RotatingWheel.lean` proves both the positive ideal-entropy theorem (`entropy = 8`
  for odd $\delta$) and the even-$\delta$ counterexample (`entropy ≤ 7`) under **both** natural
  interpretations: constant-increment step $t\delta \bmod 256$ (`wheelShiftConst`) and linearly
  accelerating triangular step $\delta \cdot t(t+1)/2 \bmod 256$ (`wheelShiftAccel`, via
  `triangular_mod_pow_two_bijective`).
- **Expected UACI approximation (§6.3, `main.tex:243–258`):** `expectedPixelAbsDiff_eq` proves
  the exact polynomial identity $\frac{1}{256}\sum_{k=0}^{255}|x - k| = (x^2 - 255 x + 32640)/256$,
  confirming the paper's exact special cases ($127.5$ and $\mathrm{UACI} = 50\%$ for pure black
  and pure white, which attain the theoretical maximum iff every pixel is $0$ or $255$), while
  clarifying that the mid-gray value (`expectedPixelAbsDiff_127`) is $64$ ($\mathrm{UACI} \approx
  25.10\%$), showing that the heuristic approximation $\approx 127.5$ at `main.tex:245` departs
  substantially from $127.5$ away from black/white extremes.
- **CPA experiment interpretation (§6.9, `main.tex:422–430`):** The paper evaluates CPA resistance
  by comparing $P_1 \oplus P_2$ and $C_1 \oplus C_2$ pixel-wise without inverting the permutation
  $\pi$. Because $C_1 \oplus C_2 = (P_1 \oplus P_2) \circ \pi$ (`encrypt_xor_encrypt`), pixel-wise
  comparison gives low SSIM even though the cipher is strictly $\mathbb{F}_2$-affine and admits
  exact keystream and permutation recovery in $1 + (\lfloor \log_2(MN) \rfloor + 1)$ chosen
  plaintexts (`cpa_full_break`).
- **Tap formula parenthesization (§3.2, `main.tex:107–116`):** Both `keyTaps` (standard precedence
  $(\sum k_i + (\prod k_i \bmod m)) \bmod 256$) and `keyTapsAlt` (outer modulus
  $((\sum k_i + \prod k_i) \bmod m) \bmod 256$) omit $k_{28}, \dots, k_{32}$
  (`keyTaps_eq_of_eq_lt_27`, `keyTapsAlt_eq_of_eq_lt_27`).
- **Joint non-vacuity witnesses:** Concrete non-degenerate intended-domain witnesses are proved in
  `QuantumKickedRotor.lean` (`momentumEnergy_evolvedState_one_five` at $K = 5$) and
  `Cryptanalysis.lean` (`idealEntropy_joint_witness` on a non-identity shuffled wheel with valid
  32-character printable ASCII key `oddDeltaKey`, and `glcm_joint_witness` on a non-diagonal
  $3 \times 3$ normalized GLCM).

## Module Overview & Source Correspondence

| Module | Source section (`main.tex`) | Key declarations (`Papers.arxiv_2603_13472.*`) | Upstream carriers reused |
| :--- | :--- | :--- | :--- |
| `Defs.lean` | §2 (`L75`), §3.2 (`L102–116`), §3.3 (`L125`), §4 (`L131–168`) | `energyToByteIndex`, `Key32`, `IsPrintableAsciiKey`, `TapTuple`, `keyTaps`, `rotationDelta`, `Image`, `encryptImage`, `decryptImage` | `BitVec 8`, `Equiv.Perm`, `Fintype`, `Int.floor` |
| `QuantumKickedRotor.lean` | §2 (`L51–77`, `eq_Ham`, `eq_ene`) | `RotorSpace`, `kickOp`, `freeRotorOp`, `floquetOp`, `evolvedState`, `norm_evolvedState`, `momentumCoeff_evolvedState_neg`, `meanMomentum_evolvedState`, `momentumEnergy_eq_half_variance`, `momentumEnergy_evolvedState_one` | `MeasureTheory.Lp`, `AddCircle.haarAddCircle`, `fourierBasis`, `LinearIsometryEquiv` (`Mathlib.Analysis.Fourier.AddCircle`) |
| `RotatingWheel.lean` | §3.1–§3.3 (`L82–127`), Abstract (`L32`) | `initWheel`, `swapWheelArray_bijective`, `natDist_le_xor`, `one_le_rotationDelta`, `triangular_mod_pow_two_bijective`, `wheelOutputPMF_eq_uniform_of_bijective`, `wheelOutput_entropy_eq_eight_const`, `wheelOutput_entropy_eq_eight_accel`, `wheelOutput_entropy_le_seven_const`, `wheelOutput_entropy_le_seven_accel` | `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.uniformOfFintype` (`CslibFrontier.Probability.Entropy`), `Equiv.swap` |
| `Encryption.lean` | §4 (`L135–169`) | `decryptImage_encryptImage`, `encryptImage_decryptImage`, `idealKeystreamEncScheme_perfectlySecret`, `tapKeyedEncScheme_not_perfectlySecret`, `key32EncScheme_not_perfectlySecret` | `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_keySpace_ge` |
| `SecurityMetrics.lean` | §6.1 (`L182–188`), §6.3 (`L221–258`), §6.4 (`L293–301`), §6.5 (`L320–333`), §6.6 (`L369–390`), §6.12 (`L480–488`) | `imageEntropy_le_eight`, `bytePMF_entropy_eq_eight_iff`, `imageEntropy_le_logb_size`, `expectedNPCR_eq`, `expectedPixelAbsDiff_eq`, `expectedUACI_bounds`, `expectedUACI_zeroImage`, `expectedUACI_whiteImage`, `expectedUACI_eq_fifty_iff`, `mse_and_psnr_decrypt_encrypt`, `abs_pearsonCorr_le_one`, `glcm*_bounds`, `abs_imageSSIM_le_one` | `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.sum_map_mul`, `WithTop ℝ`, `Finset.sum_mul_sq_le_sq_mul_sq` |
| `Cryptanalysis.lean` | §3.3 (`L125`), §6.7 (`L418–419`), §6.8 (`L420–421`), §6.9 (`L422–430`), §6.12 (`L487`) | `encrypt_xor_encrypt`, `cpa_recover_keystream`, `cpa_full_break`, `keySensitivity_refuted`, `effectiveTapSpace_ncard_le`, `keySpace_estimate_refuted`, `grover_time_refuted`, `exists_printableAsciiKey_tapX0_eq_tapY0`, `exists_printableAsciiKey_nonideal_entropy`, `ssim_nonneg_refuted`, `idealEntropy_joint_witness`, `glcm_joint_witness` | `Cslib.Probability.PMF.entropy`, `Set.ncard`, `Nat.log`, `finProdFinEquiv` |
