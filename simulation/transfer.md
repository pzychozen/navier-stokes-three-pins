# Which scales gain energy?

[Flux observations](transfer.csv) · [Reproduce the calculation](transfer.py) · [Initial data and solver](README.md)

**The energy-matched counter-rotating flow transferred energy toward both larger and smaller spatial scales at once.** At the start, modes with $2<|k|\le4$ lost 0.0008264 units of mean energy per unit time through nonlinear interaction. The modes below the band gained 0.0007493 and the modes above gained 0.0000771. This accounts for net changes across the three sets. It cannot identify individual interacting mode triples.

## Separate transfer from loss

Use the same unforced periodic integrations with $q=0.78$, $\nu=0.04$ and 36 steps of size $1/60$. At each checkpoint let $N_k$ be the retained, divergence-free projection of the Fourier coefficient of $u\times\omega$. Define the transfer into mode $k$ and flux out of the ball of radius $K$ by

$$
T_k=\mathrm{Re}\left(\overline{\widehat u_k}\cdot N_k\right),
\qquad
\Pi(K)=-\sum_{|k|\le K}T_k .
$$

A positive flux means net nonlinear transfer to higher wave numbers and shorter wavelengths. A negative flux means the opposite. The zero mode vanishes. The real Fourier transform stores one sign of the vertical wave number and counts its missing conjugate by doubling the nonzero retained vertical frequencies.

For each band $L<|k|\le K$, use box-mean normalization. Its rate of change is

$$
\dot E_{L,K}=\Pi(L)-\Pi(K)-\nu\sum_{L<|k|\le K}|k|^2|\widehat u_k|^2 .
$$

In particular, energy can fall even in a set gaining energy from nonlinear transfer. In the initial opposed flow the lowest ball through $K=2$ gained 0.0007493 by transfer while losing 0.0016102 through viscosity. Its net rate was −0.0008609.

## Measured flux at the two boundaries

These numbers are fluxes **multiplied by 1,000** at grid 72³. Co and compress have the same initial swirl. Compress reverses the meridional velocity. MatchE reverses the inner swirl and rescales both swirl coefficients to match the original total initial energy. The spatial profile changes during that adjustment.

| Time | Co at 2 | Co at 4 | MatchE at 2 | MatchE at 4 | Compress at 2 | Compress at 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | −0.3403 | −0.1754 | −0.7493 | +0.0771 | +0.3403 | +0.1754 |
| 0.2 | −0.0742 | +0.3316 | −0.7353 | +0.3015 | +0.4766 | +0.5368 |
| 0.4 | +0.1116 | +0.5387 | −0.6833 | +0.3196 | +0.5239 | +0.6188 |
| 0.6 | +0.2149 | +0.5457 | −0.6096 | +0.2521 | +0.5183 | +0.5784 |

The two opposed-flow signs persisted at all four observations. The co-rotating signs changed at different times. Reflecting across the xz plane reverses the swirl only and preserves each spherical transfer sum. Negating the reflected velocity then reverses the meridional part alone relative to the original velocity. The transfer is cubic, so this second operation negates the flux at every radius. This explains the exact co versus compress relation at initialization. Viscous evolution does not preserve that sign relation.

## Resolution and replay

The six bands end at 1, 2, 4, 8, 16 and 64. The last interval is a catch-all for the remaining corners of the Fourier cube. A radius of 64 lies beyond all retained modes on both grids. Each retained mode enters exactly one band. The nonlinear sum over the entire cube vanished within $4.61\times10^{-19}$ across the 24 snapshots. The code independently computes the time derivative from the full right hand side, checks every band and cumulative budget, and compares the global energy, dissipation and wave-number-squared weighted transfer with physical-space energy, dissipation and vortex stretching. The absolute checks use tolerance $10^{-13}$.

For radii 1, 2 and 4 the largest **unscaled** flux difference between 48³ and 72³ was below $1.25\times10^{-10}$. At radius 16 the two retained domains cut the sphere differently. The compress endpoint flux there ranged from $6.21\times10^{-10}$ to $5.12\times10^{-9}$. High-frequency relative errors can therefore be large. The observations cannot establish an infinite sequence of transfers, a persistent cascade or singularity formation.

From the repository root with NumPy installed, run the following command to recompute all 144 rows. Omit the worker flag for serial execution.

~~~sh
python simulation/transfer.py --workers 3
~~~

The CSV uses unscaled values. Each row includes one band's mean energy, signed transfer, positive dissipation and net derivative, then the flux and cumulative budget through its upper radius. The optional `--write` flag regenerates the file.
