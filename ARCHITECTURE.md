# Erdős 最小重叠问题：认证研究架构

## 1. 问题锁定与等价形式

主问题严格采用用户锁定形式：\(f:[-1,1]\to[0,1]\) 可测，\(\int_{-1}^1f=1\)，\(g=(1-f)\mathbf1_{[-1,1]}\)，零延拓，\(M(x)=\int f(t)g(x+t)\,dt\)。

实现中使用等价平移形式：\(h(u)=f(u-1)\)、\(u\in[0,2]\)，\(\int_0^2h=1\)，\(p_h(t)=\int h(x)(1-h(x+t))\,dx\)。改变符号或反射不改变上确界。所有证书均针对整个可测函数类，不假设最优函数对称、二值或有限参数化。

## 2. 证书代数与可信边界

核心是正部对偶原则。若 \(p\ge0\)、\(\int p=1\)，且已证明有限条有效不等式
\[
\int p(t)\phi_j(t)\,dt\le B_j,\qquad \lambda_j\ge0,
\]
令 \(q(t)=1+\sum_j\lambda_j(B_j-\phi_j(t))\)，则
\[
1\le\int pq\le \|p\|_\infty\int q_+,\qquad
\|p\|_\infty\ge \frac1{\int q_+}.
\]

当前基线证书使用公开 L60 精确证书的有限频率形式。对 \(h=p-1/2\)，构造
\(\Psi(t)=A-Bt^2+Dt^4+Et-\sum q_j\cos(w_jt)+\sum d_j\sin(w_jt)\)，并完成 Fourier 平方。证书在矩形 \((z,v)\in[0,1]\times[0,1/4]\) 的四个顶点验证
\[
\mathcal N(z,v)\le P\|p\|_\infty,\qquad P=\int\Psi_+.
\]
反射与互补只用于把矩符号约化到该矩形，不假设函数对称。数值搜索产生的任何浮点数都不是证明输入；可信内核只读取冻结的有理数/有限十进制数据。

## 3. 独立验证层（单方面否决）

`trusted_kernel.py` 是唯一可以把候选标记为 `CERTIFIED` 的组件：

- 纯 Python 标准库；只使用 `Fraction`、整数定点区间和初等 Taylor 界；
- 不导入求解器、NumPy、SciPy、Arb、MPFI 或网络库；
- 107 行（自检实测）；确定性 `exit 0/1`；
- 下界路径重新计算证书覆盖、符号、三角函数包络、正部积分、\(Q(z)\)、顶点比值；
- 上界路径用有理数精确计算阶梯函数真实上确界；
- 任何断言、质量、符号、覆盖、区间或目标检查失败即拒绝；
- 验证器可单方面否决总控、搜索智能体和论文撰写智能体。

## 4. 双向对拍原则

1. **下界 ≤ 已知构造**：同一下界算子估计必须严格小于每个合法阶梯函数的精确上确界。
2. **已知基线复现**：独立复现公开精确基线 \(389715084421/1024033344512\approx0.38056874466985013>0.375\)。
3. **常值对照**：\(h\equiv1/2\) 的精确上确界为 \(1/2\)。
4. **公开上界构造**：Haugland 51 阶梯函数精确上确界约为 \(0.38092685343308696\)。
5. **拒绝测试**：错误质量、篡改系数必须被拒绝。

## 5. 子智能体划分与接口

本阶段只设计，不启动子智能体。

| 智能体 | 输入 | 输出 | 写权限 |
|---|---|---|---|
| Controller | 目标、阶段门、任务树 | 下一轮任务、调度、停机决定 | `state/`、`plan/` |
| Frontier Auditor | 冻结前沿、文献/仓库快照 | `frontier_audit.json`、来源哈希 | `audits/` |
| Certificate Architect | 数学框架、失败记录 | 证书 schema、候选数学方向 | `candidates/` |
| Search Agent | 参数树、邻域、预算 | 候选证书、搜索日志 | `work/` |
| Independent Verifier | 候选字节、目标 | 通过/拒绝、精确界、日志 | `verification/` |
| Red Team | 候选、验证器、反例 | 反例、漏洞、反证报告 | `failures/` |
| Reproducibility Agent | 已通过证书 | 干净复现、哈希清单、发布包 | `releases/` |

接口契约：

- 搜索智能体只能写 `Candidate` JSON，不能写 `CERTIFIED`。
- 验证器输出 `Verdict={status, exact_lower, upper_D, margins, kernel_sha256, input_sha256, elapsed_s}`。
- Controller 仅在 `Verdict.status=PASS` 且 Frontier Auditor 确认新颖性后更新 `best_certified.json`。
- Red Team 的拒绝优先于 Controller；所有拒绝追加到 `failure_ledger.jsonl`。

## 6. 数据结构

- `CertificateCell`: 19 个矩形覆盖、7 个标量、18 组 Fourier 系数；数据与代码分离。
- `StepFunction`: `domain=[0,2]`、`values` 为精确十进制/有理数字符串、`mass=1`。
- `Candidate`: `id`、`parent_id`、`method`、`parameters`、`certificate_path`、`claimed_lower`、`error_budget`、`provenance`。
- `ParameterNode`: `id`、`parent`、`box`、`status`、`objective_interval`、`children`、`failure_ids`。
- `FailureRecord`: `timestamp`、`stage`、`direction`、`claim`、`counterexample`、`root_cause`、`next_action`。

## 7. 误差与资源纪律

- 组合量、质量、覆盖和最终比较全部精确有理数。
- 区间算术采用 \(10^{60}\) 定点标度；三角函数用 34 阶 Taylor 余项与范围缩减。
- 正部积分分别计算上下界；\(Q(z)\) 使用导数 majorant；最终向上/向下取 9 位小数。
- 求解器容差不进入证明；若未来使用求解器，只生成候选，必须重新枚举全部约束并留下严格正 margin。
- 单次脚本硬超时 280 秒；每轮落盘参数树、候选、验证日志和失败账本，支持断点续跑。

## 8. 阶段门与验收

- **G0（本轮）**：架构、极简内核、双向对拍、拒绝测试全部通过。
- **G1**：干净复现基线；冻结输入/内核/日志 SHA-256。
- **G2**：候选超过用户冻结目标 `0.38056070`，且验证器给出正 margin。
- **G3**：Frontier Auditor 检索同期公开结果；若已有更强公开结果，只记录为“超过冻结基准”，不声称新前沿。
- **G4**：第二实现或独立红队复现；发布可离线运行证书包。

## 9. 当前新颖性风险

自检使用的公开 L60 基线本身为 `0.38056874466985013`，已高于用户冻结的 `0.38056070`；其来源仓库还给出更强的后续公开下界。因此 G0 的成功只证明验证层可用，不构成新下界发现。该风险必须写入失败账本，并在 G2 后强制进行文献审计。
