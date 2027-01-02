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

package moe.qingu.nickel.neume.content;

import moe.qingu.nickel.neume.ContentNeume;
import moe.qingu.nickel.text.Texts;
import moe.qingu.nickel.text.builder.TextBuilder;

import javax.annotation.Nonnull;

/**
 * 字面量节点（字面量谱）
 * 这里的字面量节点是语法树意义上的，其路由性质是确定的，只看词
 * 如果实际上 {@link moe.qingu.nickel.command.node.literal.LiteralNode} 之类的节点其路由性质被自定义，则前面要挂一个休止节点
 */
public final class LiteralNeume extends ContentNeume<LiteralNeume> {
    private final @Nonnull String literal;

    public LiteralNeume(final @Nonnull String literal) {
        super(false);
        this.literal = literal;
    }

    @Nonnull
    public String getLiteral() {
        return literal;
    }

    @Override
    public boolean equals(@Nonnull final Object obj) {
        return obj instanceof LiteralNeume && this.literal.equals(((LiteralNeume) obj).literal);
    }

    @Override
    public int hashCode() {
        return literal.hashCode();
    }

    @Nonnull
    @Override
    public TextBuilder<?> provide() {
        return Texts.plain(literal);
    }
}
