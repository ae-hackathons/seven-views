# Indago verification for Seven Views, Two Images

Checked [revision e6b6995e](https://github.com/ae-hackathons/seven-views/tree/e6b6995e568b1e96ef9c7641c1e96498b4b85998) with Lean and Mathlib 4.19.0.

## Local kernel replay

Indago’s local Lean checker passed 80 theorem declarations in the nine modules of the moment proof. No checked module had a kernel rejection. The theorem dependencies used only standard Lean axioms.

The local run used [Indago’s Check.lean](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) on macOS. Each source was compiled in dependency order. The checker read the compiled modules as data and replayed the declarations in Lean’s kernel. This checks the formal statements as written. Establishing whether they capture the claims in the paper requires a separate review.

No hosted paper verdict is available for this revision.

This check covers the moment proof of `Tomography.seven_minimum` and its dependencies. A separate replay of all 38 repository modules rejected 62 declarations in the older geometry approach, including computations using `native_decide`. None of those rejections was in the nine modules below.

| Module | Theorem declarations |
|---|---:|
| [MomentAudit.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/MomentAudit.lean) | 7 |
| [Factors.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/Factors.lean) | 3 |
| [Renyi.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/Renyi.lean) | 4 |
| [PowerSums.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/PowerSums.lean) | 9 |
| [BinaryForms.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/BinaryForms.lean) | 14 |
| [Balance.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/Balance.lean) | 20 |
| [Parity.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/Parity.lean) | 13 |
| [Bounds.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/Bounds.lean) | 2 |
| [SevenProof.lean](https://github.com/ae-hackathons/seven-views/blob/e6b6995e568b1e96ef9c7641c1e96498b4b85998/SevenProof.lean) | 8 |
| **Total** | **80** |
