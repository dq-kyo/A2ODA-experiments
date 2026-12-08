# A²ODA: numerical experiments

This repository contains the numerical experiment code and Lean 4 formalization for *A simple adaptive accelerated optimistic dual averaging method for unconstrained convex optimization in p-norm geometry*.

In the paper, we introduce A²ODA and explain the reasoning behind its design. We show why we combine optimistic dual averaging with acceleration and how an aggregated affine lower model and a Lyapunov bound lead to the adaptive regularization rule. We prove that the iterates remain bounded, establish convergence rates under gap-dependent local smoothness, and evaluate the method on spline fitting, sparse recovery, and $\ell_r$ regression.

The Lean 4 formalization verifies the proofs of iterate boundedness, convergence rates, and calibration guarantees. [Lean 4 source code](A2ODA-lean/)

| Notebook | Content |
|---|---|
| `00_algorithms.ipynb` | A²ODA (Algorithm 1 + Calibration 1), baseline methods, metrics |
| `01_ecg.ipynb` | Problem 1: smoothed minimax spline fitting of an ECG signal ($p>2$) |
| `02_sparse_recovery.ipynb` | Problem 2: sparse recovery from coherent nonnegative measurements ($p<2$) |
| `03_lr_regression.ipynb` | Problem 3: $\ell_r$ regression, roles of $m$ and $\nu$ |

## Usage

```bash
pip install -r requirements.txt
jupyter lab
```

Run notebooks 01–03 top to bottom; each loads the shared code with `%run 00_algorithms.ipynb`. Figures are written to `figures/` as PDF and PNG. Notebook 01 downloads the ECG excerpt of `scipy.datasets` on first use.

## Protocol

- $N(\varepsilon)$: number of gradient evaluations after which the relative gap $(f(\hat x_k)-f_*)/(f(x_0)-f_*)$ stays at most $\varepsilon$ until the end of the run.
- A²ODA uses $\theta=1/2$ and $\alpha=1.1\sqrt2\,C_{m,\theta}$ with $C_{m,\theta}=1+(1+1/\theta)(1+1/m)^{m-1}$.
- Every method is run once at its default initial scale; random data use fixed seeds.

The reported results were obtained with Python 3.11.0, NumPy 1.23.5, SciPy 1.10.1, pandas 2.0.3, scikit-learn 1.3.0 and Matplotlib 3.6.3 on Windows with two BLAS threads. Gradient counts and timings can differ slightly in other numerical environments.
