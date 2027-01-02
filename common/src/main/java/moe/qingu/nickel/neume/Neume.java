/*
 * Copyright 2027 QGMoe
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2027 QGMoe
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.neume;

import moe.qingu.nickel.neume.mode.NeumeMode;
import moe.qingu.nickel.text.provider.TextProvider;
import moe.qingu.nickel.util.Either;

import javax.annotation.Nonnull;
import javax.annotation.concurrent.ThreadSafe;

@ThreadSafe
public abstract class Neume<SELF extends Neume<SELF>> implements TextProvider {

    Neume() {}

    @Nonnull
    public final CompoundNeume.Concatenation concat(final @Nonnull Neume<?> r){
        return new CompoundNeume.Concatenation(this, r);
    }

    @Nonnull
    public final CompoundNeume.Or or(final @Nonnull Neume<?> r){
        return new CompoundNeume.Or(this, r);
    }

    @Nonnull
    public abstract SELF unnest();

    @Nonnull
    public abstract Either<? extends Neume<?>, SELF,? extends Neume<?>> prune();

    @Nonnull
    public abstract NeumeForm getForm();

    @Nonnull
    public abstract NeumeMode getMode();

    @Override
    public abstract boolean equals(final @Nonnull Object obj);

    @Override
    public abstract int hashCode();
}
