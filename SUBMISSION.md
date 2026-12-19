# Seven Views, Two Images

## Description

Two pictures share no dark pixels. Scan them from seven different angles and every line count agrees. Can you tell them apart?

We prove exactly when this ambiguity first becomes possible. On the integer grid, any seven distinct lattice directions uniquely determine every picture with nine or fewer dark pixels. At ten pixels, two pictures can fool all seven scans. Try an eighth direction or flip a single pixel in the demo.

The ten-pixel example was known. Our proof closes the gap recorded by Andreas Alpers by ruling out every smaller pair, on a grid of any size. Building on Alpers’s method, we show that a smaller pair would need at least 20 occupied locations while having at most 18. Lean 4 verifies the complete argument.

## Submission fields

- Team lead — Tiago de Gaspari
- Category — Computer vision or Other
- Tags — Discrete tomography, reconstruction, combinatorics, Lean 4
- [Interactive demo](https://ae-hackathons.github.io/seven-views/)
- [GitHub project](https://github.com/ae-hackathons/seven-views)
- [Presentation](https://ae-hackathons.github.io/seven-views/talk.pdf) and [speaker notes](TALK.md)
- [Cover image](https://ae-hackathons.github.io/seven-views/cover.png)
- [Full proof](https://ae-hackathons.github.io/seven-views/paper.pdf) and [Lean theorem](https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean)
- [Historical bounds, Table 4](https://livrepository.liverpool.ac.uk/3085601/1/1441933.pdf#page=18) and [Alpers’s moment method](https://arxiv.org/abs/2612.15212)

OpenAI Codex assisted with proof discovery, code, verification and presentation. This theorem concerns exact counts for binary images. It leaves the unsigned parity question separate. Publication priority remains unconfirmed.

## Five-minute presentation

Use the two-by-two example on page 2. On page 4 switch to the demo, choose the diagonal (1,1) and trace offset −2. Try the extra direction, reset and flip one pixel. Explain the 18-versus-20 contradiction with pages 6 and 11, then close with pages 12–13. Use pages 7–10 for the detailed proof idea.
