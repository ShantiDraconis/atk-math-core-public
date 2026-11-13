# MVEI kernel check — M-Core

This folder records what the Lean 4 kernel said about the Lean sources of the private repository `ShantiDraconis/M-Core`. The sources are published in [`imports/M-Core/`](../imports/M-Core/).

## What is published

* Source: `ShantiDraconis/M-Core`, commit `eab918ee785db1507b1b25bc71733466291435bb` (2026-11-12T11:05:43Z). This is newer than the commit MVEI verified (`390e378`); the files added since then are covered in [Added after the verified commit](#added-after-the-verified-commit).
* 613 files: 607 `.lean` files and the Lake files (`lakefile.*`, `lean-toolchain`, `lake-manifest.json`), plus 2 license or origin file(s) that third-party code requires (`atk-kernel/ATK/FltRegular/LICENSE`, `atk-kernel/ATK/FltRegular/ORIGEM.md`). Paths are the same as in the source repository.
* Nothing else from the private repository is published (documents, commercial license, prompts, storefront material). The `Contaminated/` folder, which the author quarantined and marked as never evidence, is left out too.
* `SOURCES.sha256` lists every published file with its SHA-256. From the repository root: `sha256sum -c mvei/SOURCES.sha256`.

## What the kernel said

MVEI verification of 2026-11-11T21:46:03+00:00, on commit `390e3781109fa42e977d143caa9204ed94166a7b`. Each theorem was read with `Lean.collectAxioms`, the function behind `#print axioms`.

| Lean project | Lean version | Build | Closed | Conditional | Open (`sorry`) | Checked file by file: closed / conditional / open / proof error / not reached |
|---|---|---|---:|---:|---:|---|
| `.` | v4.19.0 | OK | 245 | 0 | 0 | 460 / 6 / 2 / 4 / 17 |
| `atk-kernel` | v4.34.1 | OK | 11 236 | 0 | 0 | 36 / 0 / 0 / 0 / 3 |

| Closed theorems in this repository | |
|---|---:|
| Counting each project | 11 977 |
| Unique (name + statement) | 11 959 |
| Unique, without the lemmas Lean generates itself (`eq_1`, `mk.inj`, `sizeOf_spec`, `deriving`) | 9 992 |

*Closed* means the kernel accepted the proof and it depends only on `propext`, `Classical.choice` and `Quot.sound`. It says that the statement as written in the file is proved; it does not say that an open problem is solved. Every statement is in `VERIFICACAO.json`. *Conditional* means the proof also uses axioms declared in the repository; *open* means it uses `sorry`. *Checked file by file* covers the files that no build reached: each one went through Lean whole, with a `#print axioms` for each theorem.

| Theorem | Project | State | Axioms beyond the standard three |
|---|---|---|---|
| `ATK.Experimento.rh_e_beal_postulados` | `. (file by file)` | conditional | `ATK.Experimento.S`, `ATK.Experimento.W`, `ATK.Experimento.hS` |
| `ATK.Experimento.rh_e_nao_rh` | `. (file by file)` | conditional | `ATK.Experimento.Wc` |
| `ATK.Experimento.falso` | `. (file by file)` | conditional | `ATK.Experimento.Wc` |
| `ATK.Experimento.rh_por_sorry` | `. (file by file)` | open | `sorryAx` |
| `MCore.Poincare.promote_to_kernel_endpoint` | `. (file by file)` | conditional | `MCore.Poincare.Closed3Manifold`, `MCore.Poincare.Diffeomorphic`, `MCore.Poincare.FiniteTimeExtinction`, `MCore.Poincare.RicciFlowWithSurgery`, `MCore.Poincare.S3`, `MCore.Poincare.SimplyConnected` |
| `MCore.k14_no_promotion` | `. (file by file)` | open | `sorryAx` |
| `MCore.Research.UserProgram.firewall_has_six_entries` | `. (file by file)` | conditional | `Lean.ofReduceBool` |
| `MCore.Research.UserProgram.I3State.index_next` | `. (file by file)` | conditional | `Lean.ofReduceBool` |

### Declared theorems

The `.lean` files of the verified commit declare 9 572 `theorem`/`lemma` (counting copies). The kernel checked 9 542 of them (9 539 closed, 2 conditional, 1 open). The closed count in the table above is larger: it also counts the theorems Lean generates by itself (equation lemmas, structure fields, `deriving`), which are not written in the text. For 30 the kernel has no result:

| Reason | Theorems |
|---|---:|
| checked file by file: Lean did not reach the theorem (missing import, syntax error or timeout) | 20 |
| the project built, but the file is not part of the lakefile target | 4 |
| checked file by file: the written proof does not pass the kernel | 4 |
| the file compiled, but the name did not appear in the kernel (private, mutual or macro-generated) | 2 |

### MVEI corrections

* `correcoes/imports-no-topo.patch` (import fora do início do arquivo, 1 file(s)): applies to the published sources: `git apply -p1 --directory=imports/M-Core mvei/correcoes/imports-no-topo.patch` (in order, after the ones above)
* `correcoes/renomear-imports-mathlib.patch` (import de módulo que não existe na versão do Mathlib do projeto (renomeado ou dividido), 2 file(s)): applies to the published sources: `git apply -p1 --directory=imports/M-Core mvei/correcoes/renomear-imports-mathlib.patch` (in order, after the ones above)
* `correcoes/tatica-encontrada.patch` (prova que não passava (ou axioma) que uma tática padrão fecha no kernel, 2 file(s)): applies to the published sources: `git apply -p1 --directory=imports/M-Core mvei/correcoes/tatica-encontrada.patch` (in order, after the ones above)
* `correcoes/vocabulario-lean4.patch` (grafia que o Lean 4 não lê (nome acentuado, λ/Σ/Π como nome, ∀ x y ∈ s, docstring solta, constant, tática do Mathlib sem import), 493 file(s)): made for the verified commit; it does not apply to the published commit as is
* `correcoes/z-provas-reparadas.patch` (prova que não passava no kernel (o enunciado fica igual), 18 file(s)): applies to the published sources: `git apply -p1 --directory=imports/M-Core mvei/correcoes/z-provas-reparadas.patch` (in order, after the ones above)
* `correcoes/zy-enunciados-do-autor.patch` (enunciado reescrito a pedido do autor (o original, como escrito, fica registrado), 3 file(s)): made for the verified commit; it does not apply to the published commit as is

## Added after the verified commit

Between the verified commit `390e378` and the published commit `eab918e`, 24 `.lean` files were added to `atk-kernel/` and 1 changed (`atk-kernel/ATK.lean`, which only adds their imports). No other published file changed. The MVEI tables above do not cover these files. Their 359 theorems were checked by the Lean kernel outside MVEI:

* **M-Core CI** (private repository), job "Lean 4 + Mathlib — compilação e auditoria de axiomas":
  * run 41828386817 on commit `a777620`: T1 GREEN: 8665/8665 theorems with only the standard axioms; sources_sha256 f844898a5e67989235a5fe7c5e32490a88c3e5098d11857878b901d1bb64a797
  * run 41917163252 on commit `14cb7fc`: T6 GREEN: 8741/8741 theorems with only the standard axioms; sources_sha256 1f002f591987f141cd38570a2361e04a08977cc3424475201edc031d8f03989e
  * run 42042630073 on commit `f8ee71c`: T1 GREEN: 8765/8765 theorems with only the standard axioms; sources_sha256 65198347440b822f21fb3f26f0d970a651ccfcabc4cfb3ecac4f88a4c3ddbb5f (round 105: FracoesMalha, FracoesMalhaZeros)
  * run 42060186887 on commit `d8156ac`: T1 GREEN: 8790/8790 theorems with only the standard axioms; sources_sha256 f1eec42429f70d285ddc6c9b41ef66c47f361a6082c6cea8eb6b9de7d7ab139a (rounds 105–106: FracoesLinearizacao, FracoesPrimons; the merge commits after it change only audits/)
  * run 42087496333 on commit `f51683c`: T1 GREEN: CERTIFIED 8821/8821 theorems with only the standard axioms; sources_sha256 9809bbd14ce17794246df727bf65aa6ab3957ad3775987ae22c151aa218f98bd (round 107: FracoesFermions, FracoesFermionsRH, FracoesZerosTriviais; the later commits change only audits/ and Python)
  * run 42698490788 on commit `ca9f98c`: T1 GREEN: CERTIFIED 8882/8882 theorems with only the standard axioms; sources_sha256 8269f20ad8fb3a0983ea00175e4529615a0db612ce8450cc4e20ae42c9123464 (round 109: BDPisoExato)
  * run 43026127040 on commit `db91159`: T1 GREEN: CERTIFIED 8918/8918 theorems with only the standard axioms; sources_sha256 0a62e5b47f03b3ad430bb539d9b48b537e99d54b9df4a2880c17b2ebfebed00b (round 110: BDMonoide; the same sources as the published commit)
* **Local build**: `lake build` of the added modules with Lean v4.34.1 (the `atk-kernel` toolchain) and `#print axioms` for each theorem. All depend only on `propext`, `Classical.choice` and `Quot.sound` (a few on a subset of them); the ones whose closure needs the whole Mathlib (`FracoesMalhaZeros`, `FracoesFermionsRH`, `BDPisoExato`, `BDMonoide`) were certified by the CI runs above. None uses `sorry`, `admit`, `native_decide` or a declared `axiom`.

| File | Theorems | Content |
|---|---:|---|
| `atk-kernel/ATK/ZeroClasses/PontesRH.lean` | 33 | Six proposed "bridges" to RH. Each one turns out to be a theorem, equivalent to RH, or ill-posed: `c ≤ ½` is RH, the induction step `RHAte T → RHAte (T + δ)` is RH, and Hilbert–Pólya (eigenvalue form) implies RH. |
| `atk-kernel/ATK/ZeroClasses/PontesRHAbscissa.lean` | 4 | The same `c` as the abscissa of `Σ μ(n)n^{−s}`. |
| `atk-kernel/ATK/FracoesChi.lean` | 22 | `χ = 1/p + 1/q + 1/r − 1`: trichotomy, the gap `1/42` at `(2,3,7)`, orders of the polyhedral groups, Hurwitz's bound `84(g − 1)`, Euler `V − E + F = 2`, Beal exponents and `χ`. |
| `atk-kernel/ATK/FracoesBernoulli.lean` | 20 | `ζ(−1) = −1/12`, `ζ(−3) = 1/120`, `ζ(−5)`, `ζ(−7)`, `ζ(−9)` from Bernoulli numbers; von Staudt–Clausen for small indices. |
| `atk-kernel/ATK/FracoesGama.lean` | 13 | Continued fractions with a rational tail for the ordinates of zeros of `ζ`, from rational balls taken as hypotheses. |
| `atk-kernel/ATK/FracoesEscala.lean` | 8 | Scaling law `∫‖k^a f(k·)‖^q = k^{aq−d}∫‖f‖^q`; criticality of Navier–Stokes and Yang–Mills. |
| `atk-kernel/ATK/FracoesSAT.lean` | 5 | The `7/8` clause average for 3-SAT and the binomial identity behind Schöning's walk. |
| `atk-kernel/ATK/FracoesGamaZeros.lean` | 1 | The continued fractions above for three certified zeros. |
| `atk-kernel/ATK/FracoesParRecorde.lean` | 16 | The closest pair of zeros in the certified data (12 363 187 982 787/788), from its two Arb balls taken as hypotheses: continued fractions of both fractional parts with a rational tail, the simplest fraction in each ball (minimal by Farey neighbours), the gap and `−Δγ²/2` in exact rationals, and `3/2000 < s < 1/600 < 1/400 < s` of the previous record pair. |
| `atk-kernel/ATK/FracoesSATMedia.lean` | 8 | Every 3-CNF formula with distinct variables per clause: the average number of satisfied clauses is exactly `7m/8`, and some assignment satisfies at least `7m/8` (Johnson). |
| `atk-kernel/ATK/OSLacuna.lean`, `OSTransferencia.lean`, `OSProcesso.lean`, `OSSimetria.lean`, `OSExemplo.lean` | 52 | Osterwalder–Schrader reconstruction in time: Hilbert space from a reflection-positive stationary measure, transfer matrix `e^{−tH}`, spectral gap from exponential clustering, symmetries as isometries, an example in `ℂ²` where the bound is attained. Published before as branch-only theorems (`branches/M-Core/atk_rh-rho-independent/`); now in the default branch. |
| `atk-kernel/ATK/FracoesMalha.lean` | 22 | A mesh of 16 directions `s = c + γ₁e^{ikπ/8}` around even centres: translation and mirror laws (`|ζ|` equal on conjugate directions), rings with `c ≥ 16` free of zeros with `|ζ − 1|≤ 2^{2−σ}(π²/6 − 1)` (centre 600 270: `≤ 2^{−600 253}`), the shift operator `ζ(−1−s)ζ(s)4π² = −(s+1)sζ(s+2)ζ(1−s)`, and the minimum of `|ζ(−2m−δ)|` at `m = 3` for `δ ∈ [0.13, 0.14]`. |
| `atk-kernel/ATK/FracoesMalhaZeros.lean` | 2 | With the certified first zero `γ₁`: on the 180° axis the ring of centre 8 has the smallest `|ζ|` among even centres `≤ 12`. |
| `atk-kernel/ATK/FracoesLinearizacao.lean` | 4 | Exact law near the trivial zeros: `|ζ(−2m−δ)|= 2|sin(πδ/2)|·K_m(δ)` with `K_m(δ) = (2π)^{−(2m+1+δ)}Γ(2m+1+δ)|ζ(2m+1+δ)|`, and `2δK_m ≤|ζ(−2m−δ)|≤ πδK_m` for `0 < δ < 1`. |
| `atk-kernel/ATK/FracoesPrimons.lean` | 21 | The prime gas (modes `n` with energy `log n`) as Osterwalder–Schrader data: mass gap exactly `log 2` (bound from the OS reconstruction, attained by `n = 2`) and `ζ(σ) = Tr e^{−σH}` as a limit of partial traces. |
| `atk-kernel/ATK/FracoesFermions.lean` | 14 | The fermionic prime gas: Witten index `Σ_{d∣n} μ(d) = [n = 1]`, `Σ μ(n)n^{−s} = 1/ζ(s)` for `Re s > 1`, and for every `θ`: `ζ ≠ 0` on `Re s > θ` ⟺ `1/ζ` has a holomorphic continuation to `Re s > θ` (removable singularity at `s = 1`; identity principle on the upper half-strip, `ζ(s̄) = conj ζ(s)`). |
| `atk-kernel/ATK/FracoesFermionsRH.lean` | 5 | RH ⟺ `1/ζ = Σ μ(n)n^{−s}` continues holomorphically to `Re s > ½`; the zero-free abscissa `c` equals the holomorphy abscissa of `1/ζ`. Equivalences only: RH stays open. |
| `atk-kernel/ATK/FracoesZerosTriviais.lean` | 12 | The trivial zeros are simple: `‖ζ′(−2m)‖ = (2m)!·|ζ(2m+1)|/(2(2π)^{2m}) ≠ 0` for `m ≥ 1` (limit `δ → 0⁺` of the exact law of `FracoesLinearizacao`), e.g. `|ζ′(−2)|= ζ(3)/(4π²)`. |
| `atk-kernel/ATK/ZeroClasses/BDPisoExato.lean` | 61 | Báez-Duarte weighted distance (round 109, proposal R105): the exact ceiling `TaxaDN σ κ ⟹ κ ≤ 2(σ − Θ)`, so `κ(σ) = 2(σ − Θ)` exactly, `PisoPonderado` becomes a theorem, and RH ⟺ `TaxaDN σ₀ (2σ₀ − 1)` for one fixed `σ₀ ∈ (½, 1)`. Proof via a smoothed Mertens function and its Mellin transform `K(s)/ζ(s)`. |
| `atk-kernel/ATK/ZeroClasses/BDMonoide.lean` | 36 | The same rate on a monoid of `L`-functions (round 110, proposal R110): ceiling `TaxaDNF σ κ ⟹ L ≠ 0` on `Re s > σ − κ/2`, and the join: one rate of the product certifies the zero-free region of every factor (`ζ·L_χ` under a named good-line hypothesis for `L(s, χ)`). Decides neither RH nor GRH. |

None of these theorems proves the Riemann hypothesis or any other open problem. Several are equivalences with RH, which stays open. Each theorem with its file, line and axioms is in [`AFTER_VERIFIED_COMMIT.csv`](AFTER_VERIFIED_COMMIT.csv).

## Files in this folder

* `AFTER_VERIFIED_COMMIT.csv` — the 359 theorems of the files added after the verified commit: file, line, name, axioms, state
* `VERIFICACAO.json` — each Lean project of this repository, each theorem the kernel read, its statement, its axioms and its state (`fechado` closed, `condicional` conditional, `aberto-sorry` open)
* `TEOREMAS.csv` — each declared `theorem`/`lemma`: file, line, state in the kernel (`nao_checado` = not checked) and, if not checked, why (in Portuguese)
* `BUILD_LOG.txt` — one block per project: Lean version, result, errors
* `SOURCE.json` — source commit, verified commit and dates, machine-readable
* `SOURCES.sha256` — SHA-256 of every published file

## Reproduce

```
cd imports/M-Core/<project>   # a project folder from the table above ('.' is imports/M-Core)
lake exe cache get           # only for projects that require Mathlib
lake build
```

Each project uses the Lean version in its own `lean-toolchain`, which elan installs. The MVEI pipeline that produced these results is in the author's repository and is not public.
